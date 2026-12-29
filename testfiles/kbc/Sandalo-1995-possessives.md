# Kadiwéu possession and roots beginning with *n*

## Sandalo (1995), §3.2.1, pp. 56–59 (PDF pp. 66–69)

**Class I (p. 56).** Inalienably possessed nouns require possessive marking. Table 9 lists *i-* (1SG), *Gad:-* (2SG/PL), *l-* (3SG/PL), *God:-* (1PL) and *e-* (indefinite). Sandalo states that *l-* deletes before an alveolar consonant. Before a consonant, *Gad:-* and *God:-* surface as *Ga-* and *Go-*. The indefinite *e-* of example (116) must be distinguished from the Class II alienability marker.

**Class II (p. 57).** Alienably possessed nouns can occur independently. Possession involves a classifier or the prefix *n-* ‘alienable’. Examples (117–118) distinguish *wiGadi* for non-female domestic animals and *wiqate* for female domestic animals. The generic classifier is *neb:i*. Sandalo suggests that *n-* might be a reduced form of *neb:i*. The two alternate in (119–120).

| Example | Surface | Analysis | Meaning |
| --- | --- | --- | --- |
| (119), p. 57 | *Ganeb:i aqi:di* | *Gad:-neb:i aqi:di* | your (sg/pl) river |
| (120), p. 57 | *Ganaqi:di* | *Gad:-n-aqi:di* | your (sg/pl) river |
| (127), p. 59 | *Pedro naqi:di* | *Pedro l-n-aqi:di* | Peter’s river |

The prose on p. 57 says that the classifier precedes the possessive. The segmented examples place the person prefix **before** the classifier. For the prefixed construction the implementation follows (120) and (127), with the order PERSON–ALIENABILITY–ROOT. In (119) the full classifier itself bears the person prefix and the lexical noun follows.

**Other constructions (pp. 57–59).** Two classifiers can co-occur for emphasis, each marked for possession (121). With an inalienable noun, the generic classifier can convey separation from the possessor. Both classifier and noun bear possessive morphology (122). Possession can trigger a different lexical reading, as with ‘moon’ and ‘my month’ (123–124). Genitive constructions allow either order of the two nominals (125–127) and can be recursive (128). These possessive classifiers are distinct from the deictic classifiers in the GF determiner system.

## Applying the analysis to *naigi*

The lexical analysis of *naigi* and the coalescence of adjacent *n* segments come from the discussion with Filomena Sandalo reported by Leonel de Alencar. Examples (119–120) and (127) concern *aqi:di* (project spelling *akiidi*). They illustrate the person-prefix rules but do not themselves exemplify *n+n* coalescence.

| Input | After person-prefix adjustment | Output |
| --- | --- | --- |
| *naigi* | independent root | *naigi* |
| *l-n-naigi* | *n-naigi* | *naigi* |
| *Gad:-n-naigi* | *Ga-n-naigi* | *Ganaigi* |
| *i-n-naigi* | *i-n-naigi* | *inaigi* |
| *God:-n-naigi* | *Go-n-naigi* | *Gonaigi* |

The intermediate *n-naigi* illustrates coalescence. It does not create an extra independent reading. The citation form and third-person form coincide. First-person forms and extensions to other roots are paradigm predictions.

## GF implementation and limits

The patch targets the grammar in kbc-nested.zip. It changes Path to `kbcFreeMasc "naigi" "naicoli"` and keeps City as `kbcFreeFem "nigotaGa" "nigotadi"`. For either number, an *n*-initial free stem already has the shape required after coalescence. Reusing `kbcPossessiveC` on this base gives *i-*, *Ga-*, zero and *Go-*. The free noun's independent form remains unchanged. The rule applies to every free stem beginning with *n*, including other lexemes whose individual paradigms still need confirmation.

This implements the short classifier construction. Full possessive classifiers, a general phonological transducer and changes to Class I morphology are outside this patch. The original XPOS and TBP analyses remain unchanged. Syncretism alone cannot establish a particular token’s possessor.

GF 3.12 parses *naigi* as independent Path or as Path with Her, His, Its or Their. These are five abstract trees for two morphological readings. It also produces nine trees for *niweiigi nigotaGa*. Four have City as head with a possessed Lake, one has Lake as head with independent City, and four have Lake as head with a possessed City. Both head choices are available. The extra embedded possessor interpretations and their translations require elicitation. The tree with City as head and independent Lake predicts *weiigi nigotaGa*, a useful contrast to test with Vanda.

## Installation and testing

From the repository root, using the extracted patch path, run

```bash
git apply --check /path/to/n-initial.patch
git apply /path/to/n-initial.patch
```

The archive also includes a standalone snapshot. From its extracted root, run

```bash
python3 testfiles/kbc/test-kbc-complex.py --data testfiles/kbc/kbc-n-initial.tsv
python3 testfiles/kbc/test-kbc-complex.py
```

GF 3.12 passed 48 targeted parsing checks and all 45 scored complex NP checks, with 22 unscored observations. Positive tests require the specified tree and allow additional readings. The reports record all returned trees. A successful test checks the implementation against the stated predictions, without independently validating their linguistic acceptability.
