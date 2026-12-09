# Kadiwéu GF noun-paradigm revision

This revision removes the duplicated lemma/plural pair from smart noun
entries. The old form

```gf
House = kbcNounSmart "Geladi" "Gelatedi"
  (kbcPossessiveC "Geladi" "Gelatedi") KbcMasc ;
```

becomes

```gf
House = kbcNounC "Geladi" "Gelatedi" KbcMasc ;
```

`kbcNounC`, `kbcNounV`, and `kbcNounIInitial` each take one GF lemma, its
explicit plural form, and gender. They build both the noun's number forms and
its possessive table from that pair. Plural formation is still explicit; the
paradigm does not infer a plural. The lower-level `kbcPossessiveC`,
`kbcPossessiveV`, and `kbcPossessiveIInitial` helpers remain internal to the
noun constructors.

Noun entries that previously supplied possessor-marked forms as citation
forms now use their lemma-level forms where these are documented, e.g. `watece`
for Canoe, `iwigo`/`iwicidi` for Picture, `odawa` for Husband/Wife, `odaajo`
for Knife, and `otaGa` for Word. Plurals remain `TODO` where the available
forms are possessor-marked rather than verified lemma-level plural forms. The
n-/ni- neutral-possessor series is
intentionally not implemented in this revision. Consequently, n-/ni-prefixed
forms such as `niwatece` and `niwigo` are not generated as ordinary forms by
these entries yet. TODO plural forms remain where no lemma-level plural was
established in the current source.

`Head` is added to the abstract `SimpleKind` lexicon because `GraKbc.gf`
already defines it and this revision's test covers its vowel-initial paradigm.

## Run the regression test

From this directory:

```sh
./testfiles/test-kbc-possessive-paradigms.sh
```

If GF is not on `PATH`, set `GF` to its executable path:

```sh
GF="$HOME/.ghcup/bin/gf" ./testfiles/test-kbc-possessive-paradigms.sh
```

The script builds a clean temporary copy with `gf -make`, checks the C-, V-,
and i-initial paradigm tables, verifies 2SG/2PL and 3SG/3PL syncretism while
retaining separate parameter labels, and checks parsing of `iGeladi`,
`liGeladi`, `João liGeladi`, and `liGeladi João`.
