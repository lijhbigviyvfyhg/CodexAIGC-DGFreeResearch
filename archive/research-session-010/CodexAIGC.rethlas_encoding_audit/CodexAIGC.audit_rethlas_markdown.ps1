[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)]
    [string]$Path,
    [string]$ExpectedSha256 = '',
    [int]$MinimumInlinePairs = 0,
    [int]$ExpectedDisplayPairs = -1,
    [switch]$Check
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$resolved = (Resolve-Path -LiteralPath $Path).Path
$bytes = [IO.File]::ReadAllBytes($resolved)
$utf8 = [Text.UTF8Encoding]::new($false, $true)
try {
    $text = $utf8.GetString($bytes)
}
catch {
    throw "File is not strict UTF-8: $resolved"
}

$issues = [Collections.Generic.List[object]]::new()
$line = 1
$column = 0
for ($index = 0; $index -lt $text.Length; $index++) {
    $code = [int][char]$text[$index]
    if ($code -eq 10) {
        $line++
        $column = 0
        continue
    }
    $column++
    if (($code -lt 32 -and $code -notin @(13)) -or $code -eq 127) {
        $issues.Add(
            [ordered]@{
                index = $index
                line = $line
                column = $column
                codepoint = ('U+{0:X4}' -f $code)
            }
        )
    }
}

$sha256 = [Convert]::ToHexString(
    [Security.Cryptography.SHA256]::HashData($bytes)
)
$inlineOpen = [regex]::Matches($text, '\\\(').Count
$inlineClose = [regex]::Matches($text, '\\\)').Count
$displayOpen = [regex]::Matches($text, '\\\[').Count
$displayClose = [regex]::Matches($text, '\\\]').Count
$backslashes = ($text.ToCharArray() | Where-Object { $_ -eq [char]92 }).Count

$failures = [Collections.Generic.List[string]]::new()
if ($issues.Count -gt 0) {
    $failures.Add("$($issues.Count) forbidden control characters")
}
if ($inlineOpen -ne $inlineClose) {
    $failures.Add("unbalanced inline math delimiters: $inlineOpen open, $inlineClose close")
}
if ($displayOpen -ne $displayClose) {
    $failures.Add("unbalanced display math delimiters: $displayOpen open, $displayClose close")
}
if ($inlineOpen -lt $MinimumInlinePairs) {
    $failures.Add("only $inlineOpen inline math pairs; minimum is $MinimumInlinePairs")
}
if ($ExpectedDisplayPairs -ge 0 -and $displayOpen -ne $ExpectedDisplayPairs) {
    $failures.Add("display math pair count $displayOpen; expected $ExpectedDisplayPairs")
}
if ($ExpectedSha256 -and $sha256 -ne $ExpectedSha256.ToUpperInvariant()) {
    $failures.Add("SHA-256 $sha256; expected $ExpectedSha256")
}

$result = [ordered]@{
    path = $resolved
    utf8_bytes = $bytes.Length
    characters = $text.Length
    sha256 = $sha256
    backslashes = $backslashes
    inline_math_open = $inlineOpen
    inline_math_close = $inlineClose
    display_math_open = $displayOpen
    display_math_close = $displayClose
    forbidden_control_count = $issues.Count
    forbidden_controls = $issues
    failures = $failures
    passed = ($failures.Count -eq 0)
}
$result | ConvertTo-Json -Depth 10
if ($Check -and $failures.Count -gt 0) {
    throw "Rethlas markdown audit failed: $($failures -join '; ')"
}
