param(
  [string]$LeanExe = 'C:\Users\Administrator\.elan\bin\elan.exe'
)

$ErrorActionPreference = 'Stop'

$PackageDirectory = Split-Path -Parent $MyInvocation.MyCommand.Path
$ResearchDirectory = Split-Path -Parent $PackageDirectory
$DependencyDirectory = Join-Path $ResearchDirectory 'CodexAIGC.lean_koszul_arbitrary'
$DependencySource = Join-Path $DependencyDirectory 'CodexAIGC.KoszulSparseDerivation.lean'
$MainSource = Join-Path $PackageDirectory 'CodexAIGC.TensorQuotient.lean'
$AuditSource = Join-Path $PackageDirectory 'CodexAIGC.TensorQuotientAudit.lean'
$BuildDirectory = Join-Path $PackageDirectory 'CodexAIGC.build'

if (-not (Test-Path -LiteralPath $LeanExe -PathType Leaf)) {
  throw "Lean launcher not found: $LeanExe"
}
if (-not (Test-Path -LiteralPath $DependencySource -PathType Leaf)) {
  throw "Frozen dependency source not found: $DependencySource"
}

New-Item -ItemType Directory -Force -Path $BuildDirectory | Out-Null

Write-Host 'Stage 1a: compile the frozen sparse derivation dependency read-only.'
& $LeanExe run 'leanprover/lean4:v4.31.0' lean `
  -o (Join-Path $BuildDirectory 'CodexAIGC.KoszulSparseDerivation.olean') `
  $DependencySource
if ($LASTEXITCODE -ne 0) { throw 'Stage 1a failed.' }

Write-Host 'Stage 1b: compile the quotient/universal-property module.'
$env:LEAN_PATH = $BuildDirectory
& $LeanExe run 'leanprover/lean4:v4.31.0' lean `
  -o (Join-Path $BuildDirectory 'CodexAIGC.TensorQuotient.olean') `
  $MainSource
if ($LASTEXITCODE -ne 0) { throw 'Stage 1b failed.' }

Write-Host 'Stage 2: compile the independent quoted-import audit client.'
& $LeanExe run 'leanprover/lean4:v4.31.0' lean $AuditSource
if ($LASTEXITCODE -ne 0) { throw 'Stage 2 failed.' }

Write-Host 'PASS: two-stage Lean 4.31 replay completed.'
