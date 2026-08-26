[CmdletBinding()]
param()

$ErrorActionPreference = 'Stop'
$packageDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$failures = [System.Collections.Generic.List[string]]::new()
$strictUtf8 = [System.Text.UTF8Encoding]::new($false, $true)

function Add-Failure([string]$message) {
    $script:failures.Add($message)
}

function Assert-True([bool]$condition, [string]$message) {
    if (-not $condition) { Add-Failure $message }
}

function Read-Utf8([string]$name) {
    $path = Join-Path $packageDir $name
    try {
        return $strictUtf8.GetString([System.IO.File]::ReadAllBytes($path))
    }
    catch {
        Add-Failure "invalid UTF-8: $name"
        return ''
    }
}

function Get-ControlCounts([string]$text) {
    $counts = @{}
    foreach ($character in $text.ToCharArray()) {
        $code = [int]$character
        if ((($code -lt 32) -and ($code -notin @(9, 10, 13))) -or ($code -eq 127)) {
            if (-not $counts.ContainsKey($code)) { $counts[$code] = 0 }
            $counts[$code]++
        }
    }
    return $counts
}

function Assert-Match([string]$name, [string]$pattern, [string]$message) {
    $text = Read-Utf8 $name
    if ($text -notmatch $pattern) { Add-Failure $message }
}

$required = @(
    'CodexAIGC.README.md',
    'CodexAIGC.access_log.zh-CN.md',
    'CodexAIGC.theorem_boundary.zh-CN.md',
    'CodexAIGC.rivera_page_notes.zh-CN.md',
    'CodexAIGC.literature_database.json',
    'CodexAIGC.annals_anick1985_metadata.html',
    'CodexAIGC.crossref_anick1985.json',
    'CodexAIGC.openalex_anick1985.json',
    'CodexAIGC.zbmath_anick1985.json',
    'CodexAIGC.internet_archive_issue_metadata.json',
    'CodexAIGC.jstor_pdf_access_response.html',
    'CodexAIGC.researchgate_access_response.html',
    'CodexAIGC.researchgate_legacy_pdf_access_response.html',
    'CodexAIGC.mathoverflow_q487269_answers.json',
    'CodexAIGC.mathoverflow_q487269_comments.json',
    'CodexAIGC.rivera_2607.09667v3.pdf',
    'CodexAIGC.rivera_2607.09667v3.txt',
    'CodexAIGC.rivera_2607.09667v3.source.tar',
    'CodexAIGC.rivera_zeinalian_1612.04801.pdf',
    'CodexAIGC.rivera_zeinalian_1612.04801.txt',
    'CodexAIGC.manolescu_rozenblyum_2605.08122.pdf',
    'CodexAIGC.manolescu_rozenblyum_2605.08122.txt',
    'CodexAIGC.manifest.sha256'
)

foreach ($name in $required) {
    Assert-True (Test-Path -LiteralPath (Join-Path $packageDir $name) -PathType Leaf) "missing required file: $name"
}

foreach ($file in Get-ChildItem -LiteralPath $packageDir -File) {
    Assert-True $file.Name.StartsWith('CodexAIGC.') "unprefixed file in isolated package: $($file.Name)"
}

$textExtensions = @('.md', '.json', '.txt', '.html', '.ps1', '.sha256')
$rawExtractNames = @(
    'CodexAIGC.manolescu_rozenblyum_2605.08122.txt',
    'CodexAIGC.rivera_2607.09667v3.txt',
    'CodexAIGC.rivera_zeinalian_1612.04801.txt'
)
foreach ($file in Get-ChildItem -LiteralPath $packageDir -File | Where-Object { $_.Extension -in $textExtensions }) {
    $text = Read-Utf8 $file.Name
    if ($file.Name -notin $rawExtractNames) {
        $controls = Get-ControlCounts $text
        Assert-True ($controls.Count -eq 0) "unexpected C0/DEL control character in authored/frozen text: $($file.Name)"
    }
}

$expectedRawControls = @{
    'CodexAIGC.manolescu_rozenblyum_2605.08122.txt' = @{ 12 = 6 }
    'CodexAIGC.rivera_2607.09667v3.txt' = @{ 12 = 2 }
    'CodexAIGC.rivera_zeinalian_1612.04801.txt' = @{ 2 = 5; 3 = 215; 12 = 24; 16 = 1; 17 = 1; 22 = 7 }
}
foreach ($name in $expectedRawControls.Keys) {
    $actual = Get-ControlCounts (Read-Utf8 $name)
    $expected = $expectedRawControls[$name]
    Assert-True ($actual.Count -eq $expected.Count) "raw extraction control-code alphabet mismatch: $name"
    foreach ($code in $expected.Keys) {
        Assert-True ($actual.ContainsKey([int]$code) -and $actual[[int]$code] -eq $expected[$code]) "raw extraction control count mismatch: $name U+$('{0:X4}' -f [int]$code)"
    }
}

Assert-Match 'CodexAIGC.annals_anick1985_metadata.html' 'citation_firstpage" content="87"' 'Annals first-page metadata missing'
Assert-Match 'CodexAIGC.annals_anick1985_metadata.html' 'citation_lastpage" content="112"' 'Annals last-page metadata missing'
Assert-Match 'CodexAIGC.annals_anick1985_metadata.html' '10\.2307/1971370' 'Annals DOI missing'

$crossref = Read-Utf8 'CodexAIGC.crossref_anick1985.json' | ConvertFrom-Json
Assert-True ($crossref.message.DOI -eq '10.2307/1971370') 'Crossref DOI mismatch'
Assert-True ($crossref.message.title[0] -eq 'Diophantine Equations, Hilbert Series, and Undecidable Spaces') 'Crossref title mismatch'

# OpenAlex's reconstructed abstract contains keys differing only by case, which
# Windows PowerShell ConvertFrom-Json rejects; regex checks intentionally avoid it.
Assert-Match 'CodexAIGC.openalex_anick1985.json' '"open_access":\{"is_oa":false,"oa_status":"closed"' 'OpenAlex closed-access marker missing'
Assert-Match 'CodexAIGC.openalex_anick1985.json' '"has_fulltext":false' 'OpenAlex no-fulltext marker missing'
Assert-Match 'CodexAIGC.openalex_anick1985.json' '"best_oa_location":null' 'OpenAlex null OA-location marker missing'

$zb = Read-Utf8 'CodexAIGC.zbmath_anick1985.json' | ConvertFrom-Json
Assert-True ($zb.status.status_code -eq 200) 'zbMATH API status is not 200'
Assert-True ($zb.result.identifier -eq '0584.13012') 'zbMATH identifier mismatch'
Assert-True ($zb.result.editorial_contributions[0].reviewer.name -eq 'Ralf Fröberg') 'zbMATH reviewer mismatch'

$ia = Read-Utf8 'CodexAIGC.internet_archive_issue_metadata.json' | ConvertFrom-Json
Assert-True ($ia.metadata.'access-restricted-item' -eq 'true') 'Internet Archive restricted-item marker missing'
Assert-True ($ia.metadata.collection -contains 'printdisabled') 'Internet Archive printdisabled collection marker missing'
$iaPdf = $ia.files | Where-Object { $_.name -eq 'sim_annals-of-mathematics_1985-07_122_1.pdf' }
Assert-True ($null -ne $iaPdf -and $iaPdf.private -eq 'true') 'Internet Archive private PDF marker missing'

Assert-Match 'CodexAIGC.jstor_pdf_access_response.html' '<title>Client Challenge</title>' 'JSTOR challenge response missing'
Assert-Match 'CodexAIGC.researchgate_access_response.html' '<title>ResearchGate - Temporarily Unavailable</title>' 'ResearchGate current-route restriction missing'
Assert-Match 'CodexAIGC.researchgate_legacy_pdf_access_response.html' '<title>ResearchGate - Temporarily Unavailable</title>' 'ResearchGate legacy-route restriction missing'

$mo = Read-Utf8 'CodexAIGC.mathoverflow_q487269_answers.json' | ConvertFrom-Json
Assert-True ($mo.items[0].answer_id -eq 487293) 'MathOverflow answer id mismatch'
Assert-True ($mo.items[0].owner.display_name -eq 'Nicholas Kuhn') 'MathOverflow author mismatch'
Assert-True ($mo.items[0].body -match "Thm\. 3\.3 of Anick's paper") 'MathOverflow theorem attribution missing'
Assert-True ($mo.items[0].body -match 'cells only in dimensions 2 and 4') 'MathOverflow 2/4-cell statement missing'

$moComments = Read-Utf8 'CodexAIGC.mathoverflow_q487269_comments.json' | ConvertFrom-Json
$kuhnComment = $moComments.items | Where-Object { $_.comment_id -eq 1270546 }
$hjrwComment = $moComments.items | Where-Object { $_.comment_id -eq 1270562 }
Assert-True ($null -ne $kuhnComment -and $kuhnComment.body -match 'finite complexes') 'Kuhn finite-complex clarification missing'
Assert-True ($kuhnComment.body -match 'rational homotopy groups agree, as graded vector spaces') 'Kuhn graded-vector-space predicate missing'
Assert-True ($kuhnComment.body -match 'not quite sure that this answers') 'Kuhn uncertainty disclaimer missing'
Assert-True ($null -ne $hjrwComment -and $hjrwComment.body -match 'simply connected by construction') 'HJRW simple-connectivity comment missing'

Assert-Match 'CodexAIGC.rivera_2607.09667v3.txt' 'Theorem 2\. If R is Turing computable' 'Rivera Theorem 2 missing'
Assert-Match 'CodexAIGC.rivera_2607.09667v3.txt' 'Two better questions, which remain open at moment' 'Rivera open-question sentence missing'
Assert-Match 'CodexAIGC.rivera_2607.09667v3.txt' 'connected, i\.e\. A0 = R = B0' 'Rivera strict-connected condition missing'
Assert-Match 'CodexAIGC.rivera_2607.09667v3.txt' 'See \[1\] for related results' 'Rivera Anick-related-results citation missing'

Assert-Match 'CodexAIGC.rivera_zeinalian_1612.04801.txt' 'Theorem 7\.1\. Let S be a 0-reduced simplicial set' 'Rivera-Zeinalian Theorem 7.1 missing'
Assert-Match 'CodexAIGC.rivera_zeinalian_1612.04801.txt' 'Corollary 9\.2\. For any pointed path connected space' 'Rivera-Zeinalian Corollary 9.2 missing'
Assert-Match 'CodexAIGC.rivera_zeinalian_1612.04801.txt' 'S1 = \{s0 \(x\)\}' 'Rivera-Zeinalian 1-reduced condition missing'
Assert-Match 'CodexAIGC.manolescu_rozenblyum_2605.08122.txt' 'Degree 0 generators: x1' 'Manolescu-Rozenblyum degree-zero generators missing'
Assert-Match 'CodexAIGC.manolescu_rozenblyum_2605.08122.txt' 'A0 is the free algebra' 'Manolescu-Rozenblyum A0 boundary missing'

$database = Read-Utf8 'CodexAIGC.literature_database.json' | ConvertFrom-Json
Assert-True ($database.bridge_gaps.Count -eq 3) 'literature database must contain exactly three bridge gaps'
Assert-True ($database.prohibited_inference -match 'Do not register undecidability') 'prohibited-inference guard missing'
Assert-True ($database.access_replay.Count -eq 5) 'literature database must contain five exact access replays'
Assert-Match 'CodexAIGC.access_log.zh-CN.md' 'https://www\.jstor\.org/stable/pdf/1971370\.pdf' 'exact JSTOR replay URL missing'
Assert-Match 'CodexAIGC.access_log.zh-CN.md' '00463535cf479edb39000000' 'exact ResearchGate direct-route token missing'
Assert-Match 'CodexAIGC.access_log.zh-CN.md' '不能事后把它们一一绑定' 'ResearchGate frozen-response provenance limitation missing'

$manifestPath = Join-Path $packageDir 'CodexAIGC.manifest.sha256'
if (Test-Path -LiteralPath $manifestPath) {
    $listed = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::OrdinalIgnoreCase)
    foreach ($line in Get-Content -LiteralPath $manifestPath) {
        if ($line -notmatch '^([0-9A-Fa-f]{64}) \*(.+)$') {
            Add-Failure "malformed manifest line: $line"
            continue
        }
        $expected = $Matches[1].ToUpperInvariant()
        $name = $Matches[2]
        [void]$listed.Add($name)
        $path = Join-Path $packageDir $name
        if (-not (Test-Path -LiteralPath $path -PathType Leaf)) {
            Add-Failure "manifest target missing: $name"
            continue
        }
        $actual = (Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash
        if ($actual -ne $expected) { Add-Failure "hash mismatch: $name" }
    }
    foreach ($file in Get-ChildItem -LiteralPath $packageDir -File | Where-Object { $_.Name -ne 'CodexAIGC.manifest.sha256' }) {
        Assert-True ($listed.Contains($file.Name)) "file absent from manifest: $($file.Name)"
    }
}

if ($failures.Count -gt 0) {
    Write-Host "FAIL: $($failures.Count) audit check(s) failed" -ForegroundColor Red
    foreach ($failure in $failures) { Write-Host " - $failure" -ForegroundColor Red }
    exit 1
}

$fileCount = (Get-ChildItem -LiteralPath $packageDir -File).Count
Write-Host "PASS: $fileCount prefixed files; source assertions and SHA-256 manifest verified." -ForegroundColor Green
