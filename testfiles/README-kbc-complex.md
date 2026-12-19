# Complex possessive NPs in Kadiwéu

The suite checks whether GF reconstructs the intended possessor and possessum in a complete `Item`. An analysis with the wrong head cannot satisfy a positive test on its own.

## Run the suite

Extract the archive into `~/grammyep/nheengatu/testfiles`. The scripts require Python 3 and GF 3.12. The runner copies the sibling grammar directory's GF modules to a temporary directory, then compiles GraKbc and GraPor. Set `GF` to the executable path if needed.

```bash
cd ~/grammyep/nheengatu/testfiles
python3 test-kbc-complex.py --verbose --report local-complex.tsv
```

Use `--data FILE` for another input TSV or `--grammar DIR` for another checkout. The archive contains tests only. The reference run used the supplied GraKbc and Cont from 19 December 2026 with the previously available supporting modules, including the Portuguese singular entry for *comida*.

## Reference results

| Cases | Count | Criterion |
|---|---:|---|
| Positive | 26 | Required tree present and no metavariable in any analysis |
| Negative | 10 | No complete Item parse |
| Observations | 24 | Two accepted and 22 rejected, recorded without scoring |

All 36 assertions passed. Twelve positives also require a specific Portuguese rendering of the selected tree. The [report](kbc-complex-results.tsv) records every parse in `response`. The `translation` field shows output for the selected tree when available. A blank `por` input leaves translation unscored. A failed assertion returns exit status 1.

### Why the number of cases differs from the number of sources

The [source table](kbc-complex-sources.tsv) contains 41 dependency links from the 199 sentences in kbc_unicamp-ud-test(7).conllu. These yield 38 distinct normalized phrases. The [test table](kbc-complex.tsv) adds the implicit possessor control *ica looligi* from ped-gramm-12 and 21 constructed cases. Multiple links may share a phrase, including two links in hil-data-43.

| GF outcome across the 41 links | Count |
|---|---:|
| Both inputs parse | 12 |
| Only the normalized input parses | 6 |
| Only the original input parses | 0 |
| Neither parses | 23 |

These figures measure availability of an analysis, independently of tree correctness. The six gains occur in hil-data-33, van-data-31, van-data-40, van-data-41, ped-gramm-55 and hil-data-41.

## Reading individual cases

### Normalizing an intervening possessor

In van-data-40 the surface NP *niGidowa waca lotiidi* becomes *niGidoa waaca lotiidi*. Both the determiner and possessor use StandardForm. GF returns the required tree.

```gf
Poss (mkPsor SG Cow) (ProxClassifierPL Standing (mkKind Milk))
```

The singular possessor and plural possessum occupy different positions in the tree. No Portuguese translation is required here because lexical plurality in Kadiwéu and the mass reading of Portuguese *leite* remain an open question.

### Distinguishing lexical entries

The surface possessor in van-data-31 normalizes to *nigaanigawaanigi*. Both this case and van-data-14 now require `Little_Boy`. A constructed control with *ica liwigo nigaanigi* requires `Boy`. The controls *ica Maria loiigi* and *ica loiigi Maria* exercise the corrected Community entry in both orders.

### Ambiguous possession

For ped-gramm-23, *ica nioladi lodawa* must allow Language as the head. The test uses a representative reading with Husband as possessor. Additional readings are allowed. The `other_heads` column flags alternative final `mkKind` constants for review. This simple diagnostic applies to the explicit possessive patterns tested here. It does not prove that all other readings are erroneous.

| Source | Required head | Additional heads |
|---|---|---|
| ped-gramm-22 | Language | Brother_Of_Man, Brother_Of_Woman |
| ped-gramm-23 | Language | Husband |
| hil-data-33 | Knife | Husband |

The two accepted observations, van-data-19 and hil-data-13, involve kinship terms with multiple possible lexical readings. Review the full trees before choosing a mandatory reading. A rejection can reflect incomplete normalization, missing vocabulary, a larger subtree containing a clause or a grammatical coverage gap.

## Refreshing the treebank candidates

```bash
python3 extract-kbc-complex.py ~/kadiweu/data/treebank/kbc_unicamp-ud-test.conllu --output new-sources.tsv
diff -u kbc-complex-sources.tsv new-sources.tsv
```

The extractor retains a basic `nmod:poss` link when its nominal head has a direct determiner or the possessor is a proper noun. It follows descendants, excludes punctuation and keeps contiguous spans in token order. The result may include modifiers and embedded clauses. Head and possessor are token IDs.

- `surface` joins the original FORM values. The aligned `standard_forms` column uses an underscore for an absent annotation.
- `normalized` uses StandardForm wherever present and otherwise retains FORM. Missing annotations may still need review.
- `original_input` and `phrase` apply the same initial capitalization adjustment to the original and normalized strings. Only an initial A, I or N on a DET is lowered. Internal G is preserved.

Review new candidates before updating the curated test table. The extractor never infers a gold tree from the parser. Use one row per distinct normalized phrase. Put sentence IDs in `source`, choose `accept`, `reject` or `observe`, and enter the complete required GF tree for a positive case. Separate multiple original inputs with a space, vertical bar and space. Their decisions appear in the same order in `original_results`. Those decisions are diagnostic only. Constructed cases can leave that field empty. Keep the TSV header and all six columns.
