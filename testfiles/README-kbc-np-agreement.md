# Gender agreement and number marking in Kadiwéu noun phrases

The test asks GF to parse each noun phrase as an `Item` in `GraKbc`. It checks **singular gender agreement** and records **where plural morphology can occur**. The two questions have different scoring rules.

## Reading the reported run

```text
152 passed, 0 failed, 55 observations
```

The default and verbose commands ran the same 207 cases twice. The default output lists observations and failures. The verbose output also shows every successful check. Compilation messages ending in `Writing Lex.pgf...` indicate that GF built the grammar. Scoring begins with the following rows.

| Group | Cases | GF accepted | GF rejected | Scored |
|---|---:|---:|---:|---|
| Bare nouns | 8 | 8 | 0 | Yes |
| Singular gender match | 72 | 72 | 0 | Yes |
| Singular gender mismatch | 72 | 0 | 72 | Yes |
| Number marking | 48 | 16 | 32 | No |
| Spelling and determiner probes | 7 | 0 | 7 | No |
| **Total** | **207** | **96** | **111** | **152** |

**Zero failures** means all 152 explicit expectations were met. It leaves two issues open. The grammar used in this run required matching number, and the original data shared a spelling error with the lexicon.

### How to read a line

```text
PASS accept ajo iwaalo                singular feminine noun (expected accept)
PASS reject ijo iwaalo                singular feminine noun (expected reject)
OBS  reject ijoa iwaalo               determiner only (expected observe)
```

1. The first field gives the test verdict. `PASS` means the result matched the expectation. `FAIL` means it contradicted the expectation. `OBS` means the row was left unscored.
2. The second field gives GF's decision. `accept` means GF returned an `Item` analysis. `reject` means the parser failed or could not complete an `Item`.
3. The phrase is followed by the test author's comment. In the third line, *determiner only* identifies the location of plural marking. It does not mean that the noun is missing.
4. The parenthesis repeats the TSV instruction. `expected observe` allows either outcome. A rejected observation cannot cause a test failure.

## Singular gender agreement

The test combines four nouns with six roots, three determiner spellings per gender and two gender choices. This yields 4 × 6 × 3 × 2 = **144** cases. The roots are *da*, *ni*, *na*, *di*, *jo* and *ca*. Each noun contributes 18 matched and 18 mismatched cases.

| Noun | Lexical gender | Accepted | Rejected |
|---|---|---|---|
| *iwaalo* | Feminine | *ajo iwaalo* | *ijo iwaalo* |
| *niwatece* | Feminine | *aca niwatece* | *ica niwatece* |
| *nigetegi* | Masculine | *idi nigetegi* | *adi nigetegi* |
| *akiidi* | Masculine | *niGida akiidi* | *naGada akiidi* |

### Holding the classifier constant

With *iwaalo* and the root *jo*, GF accepted *ajo*, *naGajo* and *nGajo* before the noun. It rejected *ijo*, *niGijo* and *nGijo* in the same position. The reduced proximal form loses the copied vowel after *n* but retains the gender vowel after *G*. The contrast therefore survives reduction.

The masculine nouns provide the reverse control. GF accepts *ijo nigetegi*, so the rejection of *ijo iwaalo* cannot be explained simply by a missing entry for *ijo*. These constructed pairs test agreement. They do not establish that every classifier is appropriate for every referent in discourse.

## Number marking

The number section uses four nouns, two roots (*jo* and *di*), two series (unmarked and full proximal) and three distributions of plural marking. Each distribution occurs 16 times. The singular–singular baseline already appears in the gender section.

| Determiner | Noun | Example | GF result |
|---|---|---|---|
| Singular | Singular | *ajo niwatece* | Accepted in the gender section |
| Singular | Plural | *ajo niwateceli* | Rejected in 16 of 16 cases across the set |
| Plural | Singular | *ijoa niwatece* | Rejected in 16 of 16 cases across the set |
| Plural | Plural | *ijoa niwateceli* | Accepted in 16 of 16 cases across the set |

### Why the mixed combinations fail

In the tested version of `OperKbc.gf`, the operation `kbcClassifierDeterminer` uses the same number parameter twice.

```gf
s = class.forms ! dx ! n ! k.g ++ k.s ! n
```

The first occurrence of `n` selects the determiner form. The second selects the noun form. Choosing `Pl` therefore selects both *ijoa* and *niwateceli*. Neither choice of a single `n` can produce *ijoa niwatece*.

Sandalo and Michelioudakis, in [*Classifiers and Plurality*](https://eprints.whiterose.ac.uk/117423/1/Classifiers_and_Plurality.pdf), explain that plural marking on one constituent does not require plural marking on the other. They also discuss differences in interpretation. The 32 mixed cases document a limitation of this grammar. Their rejection is not a grammaticality judgment about Kadiwéu.

### Why *ajoa* is a separate question

The tested paradigm has *ajo* and *ijo* in the singular and a shared plural *ijoa*. The form *ajoa* is absent. Consequently, rejection of *ajoa iwaalo* alone cannot tell us whether the grammar permits plural marking only on the determiner. Compare *ijoa niwatece* with *ijoa niwateceli* to change only the number of the noun.

## The spelling of the plural of *iwaalo*

Griffiths (2002, p. 84) gives **iwaalepodi**. The single-*a* spelling *iwalepodi* is a typo. The reported run predates the correction. Its eight bare-noun checks cover the singular and plural of each of the four nouns.

| Input in the original run | Result | Interpretation |
|---|---|---|
| *iwalepodi* | `PASS accept` | The erroneous spelling appeared in both the grammar and the expected data. |
| *iwaalepodi* | `OBS reject` | The correct bare plural failed to parse, but this row had no assertion. |
| *ajo iwaalepodi* | `OBS reject` | The bare noun already failed, so this row cannot isolate number. |
| *ajoa iwaalepodi* | `OBS reject` | Both words fall outside the tested inventory. |
| *ijoa iwaalepodi* | `OBS reject` | Even the shared plural determiner could not rescue the missing noun form. |

After correcting the lexicon and TSV, first check that *iwaalepodi* parses alone. Then compare *ajo iwaalepodi*, *ijoa iwaalo* and *ijoa iwaalepodi*. With the same number rule, only the last combination should parse. This is a prediction for the corrected files. The table above records the earlier run.

## Running the tests

Place `test-kbc-np-agreement.py` and `kbc-np-agreement.tsv` together in `testfiles/`, alongside the sibling directory `grammar/`. The runner requires Python 3 and GF 3.12. It compiles a temporary copy of the GF sources.

```bash
cd ~/grammyep/nheengatu/testfiles
python3 test-kbc-np-agreement.py --verbose --report kbc-np-agreement-results.tsv
```

Omit `--verbose` to hide passing checks. Use `--data FILE` for a different TSV or `--grammar DIR` for another grammar checkout. Set the environment variable `GF` to the executable path if it is outside your search path.

### Inspecting a result in GF

From the GF shell after importing `GraKbc.gf`, compare these commands.

```text
p -cat=Item -lang=GraKbc "ajo iwaalo"
p -cat=Item -lang=GraKbc "ijo iwaalo"
```

The first returned the following tree.

```text
mkItemNonDeitic (ClassifierSG GoingAway (mkKind Woman))
```

The second returned `The sentence is not complete`. This means GF found no complete analysis for the requested category. The report's `response` column preserves the parser output. The runner checks whether any analysis exists. It does not check uniqueness, the exact tree or the translation.

### Editing the TSV

Use literal tabs between the five fields. A dash in `det` represents a bare noun. The following rows illustrate how to score the corrected spelling while keeping number marking observational.

```tsv
group	expected	det	noun	comment
control	accept	-	iwaalepodi	correct plural
spelling	reject	-	iwalepodi	typo
gender	accept	ajo	iwaalo	feminine singular
gender	reject	ijo	iwaalo	masculine determiner with feminine noun
number	observe	ajo	iwaalepodi	noun only
number	observe	ijoa	iwaalo	determiner only
number	observe	ijoa	iwaalepodi	both
```

The report retains the input fields and adds `phrase`, `actual`, `status` and `response`. The runner exits with status 1 if any scored expectation fails. An unsuccessful compilation or an unexpected GF diagnostic stops the run. Changing an observation into a scored check changes the summary counts.
