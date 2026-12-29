# Possessive prefixes and bound roots in Kadiwéu

Copy these files into `~/grammyep/nheengatu/testfiles/kbc/`. The standalone runner uses Python 3 and GF 3.12. It compiles a temporary copy of the sibling `grammar/` directory.

```bash
cd ~/grammyep/nheengatu/testfiles
python3 test-kbc-np-possessives.py --verbose --report local-possessives.tsv
```

## Community and cooked food

The two Community checks now use the normalized spellings supplied in the corrected CoNLL-U excerpt. Both were already scored under the earlier spellings. The original noun is retained in `source_noun` and in the candidate list. The candidate column `community_standard_form` records only these corrections. Other rows retain the earlier extraction.

| Required phrase | Original noun | Required reading | Sources |
|---|---|---|---|
| *ica loiigi* | *loigi* | Absent, singular, Her Community | ped-gramm-17 |
| *idi Godoiigi* | *Godoigi* | Lying, singular, Our Community | hil-data-57, hil-data-59, van-data-64, van-data-66 |

The first check uses *Her* as one representative third-person reading. Additional readings are allowed. In the second, *Our* marks a plural possessor while the community remains singular. The checked input is the extracted pair, so the sentence with *midi* is preserved in the source table.

The previously observed *ica looligi* now requires a possessed Cooked_Food reading. This accounts for the extra scored case. The reference run used GF 3.12 with the corrected Community entry and a temporary singular Cooked_Food entry matching the supplied examples.

## From corpus to tests

The [candidate list](kbc-possessive-candidates.tsv) records 48 basic `det` links to a `NOUN` with `Person[psor]` in the 199 sentences of `kbc_unicamp-ud-test(5).conllu`. It preserves token IDs, original spelling, the noun lemma and features, and sentence text. This criterion can miss possessive forms with incomplete annotation. It does not establish a segmentation for each word.

The test phrase places the determiner before the noun and lowercases only the determiner's first letter. Internal *G* is preserved. There are 37 adjacent links and 11 projected pairs. A projected pair abstracts away other material or order. Consult the sentence before citing it as a contiguous NP.

The [test data](kbc-np-possessives.tsv) group repeated pairs by phrase. The 30 distinct pairs include 13 positive regression cases from the current coverage and 17 observations. A missing analysis for a corpus candidate is a coverage question. It does not establish ungrammaticality. Inspect the [results](kbc-np-possessives-results.tsv) for the exact parser response. The additional 23 scored cases are constructed controls.

## A minimal contrast

| Form | Expected | Reason |
|---|---|---|
| *ajo liwatece* | Accept | Third-person possessor, attested in ped-gramm-1 and ped-gramm-2 |
| *liwatece* | Accept | The determiner can be silent |
| *ajo iwatece* | Accept | First-person possessor |
| *ajo niwatece* | Accept | The nonpossessed form can head an NP |
| *ijo liwatece* | Reject | Masculine singular determiner with a feminine noun |
| *ajo watece* | Reject | An overt determiner cannot license the bare bound root |
| *watece* | Reject | The bound root cannot realize an Item alone |

The prefix on *liwatece* indexes the possessor. The determiner agrees with the possessed noun. The four readings with `Her`, `His`, `Its` and `Their` count as one accepted phrase.

## Adding cases

Append tab-separated rows to the input TSV. Use `-` for a silent determiner. An empty final field disables the tree check. The following example adds a reduced proximal form and its mismatched counterpart.

```tsv
group	expected	det	noun	comment	required_tree	source_noun
constructed	accept	nGajo	liwatece	reduced proximal	Poss_ Her Canoe	
gender	reject	nGijo	liwatece	mismatched gender		
```

For `accept`, GF must return an Item and the supplied substring must occur in at least one analysis. For `reject`, any Item analysis fails the test. Use `observe` for unresolved cases. Leave the last field empty for rejections and observations. Check noun-specific morphology before stripping prefixes. A lexical citation form can coincide with an inflected word.

The reference run used the available classifier grammar and yielded **36 passed, 0 failed, 17 observations**. These counts describe the selected cases and do not measure accuracy on unseen data.
