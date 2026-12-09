[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)]
    [string]$RolloutPath,
    [Parameter(Mandatory = $true)]
    [string]$OutputPath,
    [int]$Ordinal = 265,
    [string]$TargetRelativePath =
        'results/CodexAIGC.dg_free_112_minimal_hochschild/blueprint.md',
    [string]$ExpectedSha256 =
        'D4A485BB25400A719962C5E5B6D46C05FB5AD019D93C9FFD35696D628DB59504',
    [switch]$Force
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$rolloutResolved = (Resolve-Path -LiteralPath $RolloutPath).Path
$outputFull = [IO.Path]::GetFullPath($OutputPath)
$targetMarker = "*** Add File: $TargetRelativePath"
$matches = [Collections.Generic.List[object]]::new()

foreach ($line in [IO.File]::ReadLines($rolloutResolved)) {
    try {
        $record = $line | ConvertFrom-Json -Depth 100
    }
    catch {
        continue
    }
    if (
        $record.ordinal -eq $Ordinal -and
        $record.type -eq 'response_item' -and
        $record.payload.type -eq 'custom_tool_call'
    ) {
        $toolInput = [string]$record.payload.input
        if ($toolInput.Contains($targetMarker)) {
            $matches.Add($record)
        }
    }
}

if ($matches.Count -ne 1) {
    throw "Expected exactly one rollout record at ordinal $Ordinal containing $targetMarker; found $($matches.Count)."
}

$source = [string]$matches[0].payload.input
$prefix = 'const patch = "'
$suffix = '";' + [char]10 + 'text(await tools.apply_patch(patch));'
$start = $source.IndexOf($prefix, [StringComparison]::Ordinal)
$end = $source.LastIndexOf($suffix, [StringComparison]::Ordinal)
if ($start -lt 0 -or $end -lt 0 -or $end -le $start) {
    throw 'Could not locate the JavaScript string literal that held the patch.'
}

$encoded = $source.Substring(
    $start + $prefix.Length,
    $end - ($start + $prefix.Length)
)

# Decode only transport escapes. Unknown escapes are deliberately preserved:
# they are LaTeX sequences that V8 destroyed in the executed tool call.
$builder = [Text.StringBuilder]::new()
for ($index = 0; $index -lt $encoded.Length; $index++) {
    $current = $encoded[$index]
    if ($current -eq [char]92 -and $index + 1 -lt $encoded.Length) {
        $next = $encoded[$index + 1]
        $after = if ($index + 2 -lt $encoded.Length) {
            $encoded[$index + 2]
        }
        else {
            [char]0
        }
        if ($next -eq 'n' -and ($after -eq '+' -or $after -eq '*')) {
            [void]$builder.Append([char]10)
            $index++
            continue
        }
        if ($next -eq '"') {
            [void]$builder.Append('"')
            $index++
            continue
        }
        if ($next -eq [char]92) {
            [void]$builder.Append([char]92)
            $index++
            continue
        }
    }
    [void]$builder.Append($current)
}

$decodedPatch = $builder.ToString()
[string[]]$patchLines = $decodedPatch.Split([char]10)
if ($patchLines.Count -lt 4 -or $patchLines[0] -ne '*** Begin Patch') {
    throw 'Recovered text is not an apply_patch payload.'
}

$markerLine = [Array]::IndexOf($patchLines, $targetMarker)
$endLine = [Array]::IndexOf($patchLines, '*** End Patch')
if ($markerLine -lt 0 -or $endLine -le $markerLine) {
    throw 'Recovered patch does not contain the expected add-file section.'
}

$bodyLines = [Collections.Generic.List[string]]::new()
for ($lineIndex = $markerLine + 1; $lineIndex -lt $endLine; $lineIndex++) {
    if (-not $patchLines[$lineIndex].StartsWith('+')) {
        throw "Unexpected non-add patch line at decoded line $($lineIndex + 1)."
    }
    $bodyLines.Add($patchLines[$lineIndex].Substring(1))
}

$body = [string]::Join([char]10, $bodyLines) + [char]10
$utf8 = [Text.UTF8Encoding]::new($false, $true)
$bodyBytes = $utf8.GetBytes($body)
$sha256 = [Convert]::ToHexString(
    [Security.Cryptography.SHA256]::HashData($bodyBytes)
)
if ($ExpectedSha256 -and $sha256 -ne $ExpectedSha256.ToUpperInvariant()) {
    throw "Recovered SHA-256 $sha256 does not match expected $ExpectedSha256."
}

$controls = @(
    $body.ToCharArray() |
        Where-Object {
            ([int]$_ -lt 32) -and ([int]$_ -notin @(10, 13))
        }
)
if ($controls.Count -ne 0) {
    throw "Recovered candidate unexpectedly contains $($controls.Count) forbidden control characters."
}

$outputParent = Split-Path -Parent $outputFull
if (-not (Test-Path -LiteralPath $outputParent)) {
    [IO.Directory]::CreateDirectory($outputParent) | Out-Null
}
if ((Test-Path -LiteralPath $outputFull) -and -not $Force) {
    throw "Output already exists: $outputFull. Pass -Force only for an intentional replacement."
}

$temporary = "$outputFull.tmp.$([guid]::NewGuid().ToString('N'))"
[IO.File]::WriteAllBytes($temporary, $bodyBytes)
try {
    Move-Item -LiteralPath $temporary -Destination $outputFull -Force:$Force
}
finally {
    if (Test-Path -LiteralPath $temporary) {
        Remove-Item -LiteralPath $temporary -Force
    }
}

$inlineOpen = [regex]::Matches($body, '\\\(').Count
$inlineClose = [regex]::Matches($body, '\\\)').Count
$displayOpen = [regex]::Matches($body, '\\\[').Count
$displayClose = [regex]::Matches($body, '\\\]').Count

[ordered]@{
    source_rollout = $rolloutResolved
    source_ordinal = $Ordinal
    target_relative_path = $TargetRelativePath
    output_path = $outputFull
    utf8_bytes = $bodyBytes.Length
    characters = $body.Length
    sha256 = $sha256
    forbidden_control_characters = $controls.Count
    inline_math_open = $inlineOpen
    inline_math_close = $inlineClose
    display_math_open = $displayOpen
    display_math_close = $displayClose
} | ConvertTo-Json -Depth 5

