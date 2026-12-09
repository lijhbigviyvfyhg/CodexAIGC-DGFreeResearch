[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)]
    [string]$RepositoryRoot,
    [Parameter(Mandatory = $true)]
    [string]$RolloutPath,
    [string]$ProblemId =
        'CodexAIGC.dg_free_112_minimal_hochschild',
    [int]$Ordinal = 265,
    [string]$ExpectedCleanSha256 =
        'D4A485BB25400A719962C5E5B6D46C05FB5AD019D93C9FFD35696D628DB59504',
    [string]$VerifierBaseUrl = 'http://127.0.0.1:28091'
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$repo = (Resolve-Path -LiteralPath $RepositoryRoot).Path
$generationRoot = [IO.Path]::GetFullPath(
    (Join-Path $repo 'agents/generation')
)
$verificationResultsRoot = [IO.Path]::GetFullPath(
    (Join-Path $repo 'agents/verification/results')
)
$resultDir = [IO.Path]::GetFullPath(
    (Join-Path $generationRoot "results/$ProblemId")
)
$allowedResultRoot = [IO.Path]::GetFullPath(
    (Join-Path $generationRoot 'results')
)
if (-not $resultDir.StartsWith(
    $allowedResultRoot + [IO.Path]::DirectorySeparatorChar,
    [StringComparison]::OrdinalIgnoreCase
)) {
    throw "Resolved result directory escapes the intended result root: $resultDir"
}
if (-not (Test-Path -LiteralPath $resultDir)) {
    throw "Result directory does not exist: $resultDir"
}

$active = @(
    Get-CimInstance Win32_Process |
        Where-Object {
            $_.ProcessId -ne $PID -and
            $_.Name -match 'codex|node|python|pwsh' -and
            [string]$_.CommandLine -like "*$ProblemId*"
        }
)
if ($active.Count -gt 0) {
    $description = $active |
        ForEach-Object { "$($_.ProcessId):$($_.Name)" }
    throw "Refusing to mutate or reverify while matching processes are active: $($description -join ', ')"
}

$healthParams = @{
    Uri = "$VerifierBaseUrl/health"
    Method = 'Get'
    TimeoutSec = 30
}
$health = Invoke-RestMethod @healthParams
if ($health.status -ne 'ok') {
    throw "Verifier health check failed at $VerifierBaseUrl."
}

$stamp = [DateTime]::UtcNow.ToString('yyyyMMddTHHmmssZ')
$recoveryScript = Join-Path $PSScriptRoot 'CodexAIGC.recover_blueprint_from_rollout.ps1'
$auditScript = Join-Path $PSScriptRoot 'CodexAIGC.audit_rethlas_markdown.ps1'
$candidate = Join-Path $PSScriptRoot "CodexAIGC.recovered_blueprint_candidate.$stamp.md"

$recoverParams = @{
    RolloutPath = $RolloutPath
    OutputPath = $candidate
    Ordinal = $Ordinal
    TargetRelativePath = "results/$ProblemId/blueprint.md"
    ExpectedSha256 = $ExpectedCleanSha256
}
& $recoveryScript @recoverParams

$auditParams = @{
    Path = $candidate
    ExpectedSha256 = $ExpectedCleanSha256
    MinimumInlinePairs = 200
    ExpectedDisplayPairs = 40
    Check = $true
}
& $auditScript @auditParams

$archives = [Collections.Generic.List[object]]::new()
foreach ($name in @('blueprint_verified.md', 'blueprint.md')) {
    $sourcePath = Join-Path $resultDir $name
    if (-not (Test-Path -LiteralPath $sourcePath)) {
        continue
    }
    $sourceHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $sourcePath).Hash
    $stem = [IO.Path]::GetFileNameWithoutExtension($name)
    $classification = if ($sourceHash -eq $ExpectedCleanSha256.ToUpperInvariant()) {
        'pre-clean-reverify'
    }
    else {
        'encoding-corrupt'
    }
    $archiveName = "CodexAIGC.$stem.$classification.$stamp.md"
    $archivePath = Join-Path $resultDir $archiveName
    if (Test-Path -LiteralPath $archivePath) {
        throw "Archive target already exists: $archivePath"
    }
    Move-Item -LiteralPath $sourcePath -Destination $archivePath
    $archives.Add(
        [ordered]@{
            original_name = $name
            original_sha256 = $sourceHash
            archive_path = $archivePath
        }
    )
}

$draftPath = Join-Path $resultDir 'blueprint.md'
Copy-Item -LiteralPath $candidate -Destination $draftPath
$draftHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $draftPath).Hash
if ($draftHash -ne $ExpectedCleanSha256.ToUpperInvariant()) {
    throw "Restored draft hash changed during copy: $draftHash"
}

$auditParams.Path = $draftPath
& $auditScript @auditParams

$beforeRuns = @{}
if (Test-Path -LiteralPath $verificationResultsRoot) {
    foreach ($directory in Get-ChildItem -LiteralPath $verificationResultsRoot -Directory) {
        $beforeRuns[$directory.FullName] = $true
    }
}

$statementPath = Join-Path $generationRoot "data/$ProblemId.md"
$statement = [IO.File]::ReadAllText($statementPath, [Text.Encoding]::UTF8)
$proof = [IO.File]::ReadAllText($draftPath, [Text.Encoding]::UTF8)
$statementBytes = [Text.UTF8Encoding]::new($false).GetBytes($statement)
$statementHash = [Convert]::ToHexString(
    [Security.Cryptography.SHA256]::HashData($statementBytes)
).ToLowerInvariant().Substring(0, 12)
$requestJson = [ordered]@{
    statement = $statement
    proof = $proof
} | ConvertTo-Json -Depth 5 -Compress
$requestBytes = [Text.UTF8Encoding]::new($false).GetBytes($requestJson)

# Call only the verification API; do not resume or spawn a generation agent.
$verifyParams = @{
    Uri = "$VerifierBaseUrl/verify"
    Method = 'Post'
    ContentType = 'application/json; charset=utf-8'
    Body = $requestBytes
    TimeoutSec = 3600
}
$response = Invoke-RestMethod @verifyParams

$newRuns = @(
    Get-ChildItem -LiteralPath $verificationResultsRoot -Directory |
        Where-Object {
            -not $beforeRuns.ContainsKey($_.FullName) -and
            $_.Name -like "*_$statementHash*"
        }
)
if ($newRuns.Count -ne 1) {
    throw "Expected one new verifier run for statement hash $statementHash; found $($newRuns.Count)."
}

$verificationPath = Join-Path $newRuns[0].FullName 'verification.json'
if (-not (Test-Path -LiteralPath $verificationPath)) {
    throw "Canonical verifier output is missing: $verificationPath"
}
$canonical = Get-Content -Raw -LiteralPath $verificationPath |
    ConvertFrom-Json -Depth 100
$criticalCount = @($canonical.verification_report.critical_errors).Count
$gapCount = @($canonical.verification_report.gaps).Count
$passed = (
    $canonical.verdict -eq 'correct' -and
    $criticalCount -eq 0 -and
    $gapCount -eq 0
)

$publishedPath = $null
$publishedHash = $null
if ($passed) {
    $publishedPath = Join-Path $resultDir 'blueprint_verified.md'
    if (Test-Path -LiteralPath $publishedPath) {
        throw "Refusing to overwrite an existing published blueprint: $publishedPath"
    }
    Move-Item -LiteralPath $draftPath -Destination $publishedPath
    $publishedHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $publishedPath).Hash
    if ($publishedHash -ne $ExpectedCleanSha256.ToUpperInvariant()) {
        throw "Published clean blueprint hash changed: $publishedHash"
    }
}

$receipt = [ordered]@{
    schema = 'CodexAIGC.rethlas-clean-reverification-receipt-v1'
    timestamp_utc = [DateTime]::UtcNow.ToString('o')
    problem_id = $ProblemId
    source_rollout = (Resolve-Path -LiteralPath $RolloutPath).Path
    source_ordinal = $Ordinal
    recovered_candidate = $candidate
    submitted_proof_sha256 = $draftHash
    archived_prior_outputs = $archives
    verifier_base_url = $VerifierBaseUrl
    verification_run_id = $newRuns[0].Name
    verification_json = $verificationPath
    verification_json_sha256 = (
        Get-FileHash -Algorithm SHA256 -LiteralPath $verificationPath
    ).Hash
    verdict = $canonical.verdict
    critical_error_count = $criticalCount
    gap_count = $gapCount
    published = $passed
    published_path = $publishedPath
    published_sha256 = $publishedHash
}
$receiptPath = Join-Path $resultDir "CodexAIGC.clean_reverification_receipt.$stamp.json"
$receiptText = $receipt | ConvertTo-Json -Depth 20
[IO.File]::WriteAllText(
    $receiptPath,
    $receiptText + [Environment]::NewLine,
    [Text.UTF8Encoding]::new($false)
)

$receipt | ConvertTo-Json -Depth 20
if (-not $passed) {
    throw "Clean verifier rejected the recovered proof. Draft remains at $draftPath."
}
