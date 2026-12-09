[CmdletBinding()]
param(
    [string]$SourceRoot = $PSScriptRoot,
    [string]$OutputZip = (Join-Path (Split-Path -Parent $PSScriptRoot) 'CodexAIGC.DGFreeResearch.slim.zip'),
    [switch]$KeepStage
)

$ErrorActionPreference = 'Stop'
$source = (Resolve-Path -LiteralPath $SourceRoot).Path
$parent = Split-Path -Parent $source
$stage = Join-Path $parent 'CodexAIGC.DGFreeResearch.slim.stage'

if ((Split-Path -Leaf $stage) -ne 'CodexAIGC.DGFreeResearch.slim.stage') {
    throw "Unexpected stage path: $stage"
}
if (Test-Path -LiteralPath $stage) {
    Remove-Item -LiteralPath $stage -Recurse -Force
}
New-Item -ItemType Directory -Path $stage | Out-Null

$allowedExtensions = @(
    '.md', '.py', '.lean', '.ps1', '.cs', '.tex', '.json', '.jsonl',
    '.toml', '.yml', '.yaml', '.sql', '.csv', '.tsv', '.sha256'
)
$excludedDirectoryNames = @('__pycache__', '.git', 'CodexAIGC.build', '.venv', 'venv')
$maxBytes = 1MB
$rootDatabase = Join-Path $source 'CodexAIGC.research.sqlite3'
$selected = [System.Collections.Generic.List[System.IO.FileInfo]]::new()
$excluded = [System.Collections.Generic.List[object]]::new()

foreach ($file in Get-ChildItem -LiteralPath $source -Recurse -File -Force) {
    $relative = [System.IO.Path]::GetRelativePath($source, $file.FullName)
    $segments = $relative -split '[\\/]'
    $reason = $null
    if ($segments | Where-Object { $_ -in $excludedDirectoryNames }) {
        $reason = 'cache/build/git directory'
    } elseif ($file.FullName -eq $rootDatabase) {
        $reason = $null
    } elseif ($file.Name -like '*.layout.txt' -or $file.Name -like '*.clean.txt') {
        $reason = 'derived PDF text'
    } elseif ($file.Extension.ToLowerInvariant() -notin $allowedExtensions) {
        $reason = 'binary/raw extension'
    } elseif ($file.Length -gt $maxBytes) {
        $reason = 'large generated payload (>1 MiB)'
    }

    if ($null -eq $reason) {
        $selected.Add($file)
    } else {
        $excluded.Add([ordered]@{ path = $relative.Replace('\','/'); reason = $reason; bytes = $file.Length })
    }
}

foreach ($file in $selected) {
    $relative = [System.IO.Path]::GetRelativePath($source, $file.FullName)
    $destination = Join-Path $stage $relative
    $destinationDirectory = Split-Path -Parent $destination
    if (-not (Test-Path -LiteralPath $destinationDirectory)) {
        New-Item -ItemType Directory -Path $destinationDirectory -Force | Out-Null
    }
    Copy-Item -LiteralPath $file.FullName -Destination $destination
}

$contents = @'
# CodexAIGC DG Free Research — slim package

This archive is a compact, reproducible research handoff. It keeps the root
theorem/ledger/session documents, SQLite database and initializer, authored
proof/checking source, Lean files, certificates, manifests, and paper metadata.

It intentionally omits downloaded PDFs, raw/extracted paper text, compiled
executables and bytecode, build caches, and generated payloads larger than
1 MiB. The full private GitHub repository retains those materials.

Rebuild this archive from the full repository with:

```powershell
& .\CodexAIGC.package_slim.ps1
```

See `CodexAIGC.slim_manifest.json` for the exact included-file SHA-256 list and
the exclusion summary.
'@
Set-Content -LiteralPath (Join-Path $stage 'CodexAIGC.SLIM_CONTENTS.md') -Value $contents -Encoding utf8NoBOM

$manifestFiles = @()
foreach ($file in Get-ChildItem -LiteralPath $stage -Recurse -File | Sort-Object FullName) {
    $relative = [System.IO.Path]::GetRelativePath($stage, $file.FullName).Replace('\','/')
    if ($relative -eq 'CodexAIGC.slim_manifest.json') { continue }
    $manifestFiles += [ordered]@{
        path = $relative
        bytes = $file.Length
        sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $file.FullName).Hash.ToLowerInvariant()
    }
}
$manifest = [ordered]@{
    schema = 'CodexAIGC.slim-package.v1'
    source = 'CodexAIGC.DGFreeResearch'
    created_at = (Get-Date).ToString('o')
    inclusion_rule = 'authored/replay text and source <=1 MiB, plus root SQLite database'
    included_count = $manifestFiles.Count
    excluded_count = $excluded.Count
    included_files = $manifestFiles
    exclusions_by_reason = @(
        $excluded | Group-Object reason | Sort-Object Name | ForEach-Object {
            [ordered]@{ reason = $_.Name; count = $_.Count; bytes = ($_.Group | Measure-Object bytes -Sum).Sum }
        }
    )
}
$manifest | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath (Join-Path $stage 'CodexAIGC.slim_manifest.json') -Encoding utf8NoBOM

$outputParent = Split-Path -Parent $OutputZip
if (-not (Test-Path -LiteralPath $outputParent)) {
    New-Item -ItemType Directory -Path $outputParent -Force | Out-Null
}
if (Test-Path -LiteralPath $OutputZip) {
    Remove-Item -LiteralPath $OutputZip -Force
}
Compress-Archive -Path (Join-Path $stage '*') -DestinationPath $OutputZip -CompressionLevel Optimal

Add-Type -AssemblyName System.IO.Compression.FileSystem
$archive = [System.IO.Compression.ZipFile]::OpenRead($OutputZip)
try {
    $entryCount = $archive.Entries.Count
    if ($entryCount -ne ($manifestFiles.Count + 1)) {
        throw "ZIP entry mismatch: expected $($manifestFiles.Count + 1), got $entryCount"
    }
} finally {
    $archive.Dispose()
}

$result = [ordered]@{
    zip = (Resolve-Path -LiteralPath $OutputZip).Path
    bytes = (Get-Item -LiteralPath $OutputZip).Length
    sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $OutputZip).Hash.ToLowerInvariant()
    entries = $entryCount
    stage = $stage
}
$result | ConvertTo-Json

if (-not $KeepStage) {
    Remove-Item -LiteralPath $stage -Recurse -Force
}
