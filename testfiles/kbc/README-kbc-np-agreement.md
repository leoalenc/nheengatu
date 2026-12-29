# Gender agreement and number marking in Kadiwéu noun phrases

The test asks GF to parse each noun phrase as an `Item` in `GraKbc`. It checks **singular gender agreement** and records **where plural morphology can occur**. The two questions have different scoring rules.

## Results after correcting *iwaalepodi*

The [cleaned report](kbc-np-agreement-results.tsv) retains one row per phrase from the recorded GF run. The [input data](kbc-np-agreement.tsv) contain its first five columns.

| Group | Unique phrases | Accepted | Rejected | Scored |
|---|---:|---:|---:|---|
| Bare nouns | 8 | 8 | 0 | Yes |
| Singular gender match | 72 | 72 | 0 | Yes |
| Singular gender mismatch | 72 | 0 | 72 | Yes |
| Number marking | 48 | 16 | 32 | No |
| Determiner probes with *ajoa* | 3 | 0 | 3 | No |
| **Total** | **203** | **96** | **107** | **152** |

### Why the counts changed

The original run reported **152 passed, 0 failed, 55 observations**. Four phrases appeared twice. In each pair both the parser decision and the full GF response agreed. For *iwaalepodi* we kept the scored control. For *ajo iwaalepodi* and *ijoa iwaalepodi* we kept the number observations. For *ajoa iwaalepodi* we kept the determiner probe.

With the same grammar, the expected summary is **152 passed, 0 failed, 51 observations**. The default command prints observations and failures. Add `--verbose` to see the 152 successful checks too.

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

## Worked example with *iwaalo* and *iwaalepodi*

Griffiths (2002, p. 84) gives *iwaalepodi* as the plural of *iwaalo*. The corrected lexical entry is now reflected in the recorded analyses.

| Phrase | GF result | Interpretation |
|---|---|---|
| *iwaalepodi* | `ThePL (mkKind Woman)` | The plural is available independently. |
| *ajo iwaalepodi* | Incomplete | Only the noun carries plural marking. |
| *ijoa iwaalo* | Incomplete | Only the determiner carries plural marking. |
| *ijoa iwaalepodi* | `ClassifierPL GoingAway (mkKind Woman)` | Both constituents carry plural marking. |
| *ajoa iwaalepodi* | Failure at token 1 | The parser cannot use *ajoa* in this position. |

The table omits the outer `mkItemNonDeitic` constructor for readability. Because the bare plural and the combination with *ijoa* both parse, the failure of *ajo iwaalepodi* can now be interpreted without the earlier spelling uncertainty. The shared plural *ijoa* occurs with both feminine *iwaalepodi* and masculine *nigetedi*.

The three `spelling` rows pair *ajoa* with *iwaalo*, *iwaalepodi* and *nigetedi*. They document the determiner inventory and are excluded from the number counts.

## Running the tests

Place `test-kbc-np-agreement.py` and `kbc-np-agreement.tsv` together in `testfiles/kbc/`, alongside the sibling directory `grammar/`. The runner requires Python 3 and GF 3.12. It compiles a temporary copy of the GF sources.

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
gender	accept	ajo	iwaalo	feminine singular
gender	reject	ijo	iwaalo	masculine determiner with feminine noun
number	observe	ajo	iwaalepodi	noun only
number	observe	ijoa	iwaalo	determiner only
number	observe	ijoa	iwaalepodi	both
```

The report retains the input fields and adds `phrase`, `actual`, `status` and `response`. The runner exits with status 1 if any scored expectation fails. An unsuccessful compilation or an unexpected GF diagnostic stops the run. Changing an observation into a scored check changes the summary counts.
