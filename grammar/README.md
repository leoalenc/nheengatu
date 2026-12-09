# Kadiwéu GF noun-paradigm revision

This revision removes the duplicated lemma/plural pair from smart noun
entries. For an ordinary C-initial stem, the redundant nested paradigm is
replaced by `kbcNounC lemma plural gender`. House follows the same I-initial
paradigm as Picture because Griffiths gives its root as *-iGeladi*.

`kbcNounC`, `kbcNounV`, and `kbcNounIInitial` take a lexical possession class
(`KbcBound` or `KbcOptional`), one GF lemma, its explicit plural form, and
gender. The class controls whether the lemma can occur without an overt
possessor; the onset-specific paradigm independently generates the possessed
forms. `KbcBound` suppresses bare noun forms while retaining every possessive
cell. `KbcOptional` licenses both bare and possessed uses. Plural formation is
still explicit; the paradigm does not infer a plural. The lower-level `kbcPossessiveC`,
`kbcPossessiveV`, and `kbcPossessiveIInitial` helpers remain internal to the
noun constructors.

For C-initial stems, the shared helper `kbcThirdPersonC` checks the first
character. Before an n-initial stem it returns the stem without the 3rd-person
*l-* prefix, matching XFST `l+n -> n` (for example, *nioxoa*); before other
consonants it supplies *li-*. This applies to both the singular lemma and the
explicit plural base, so the 3SG and 3PL cells remain distinct analyses with
syncretic forms. It does not implement the separate unknown-possessor `n-/ni-`
prefix series, which remains deferred.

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

From the extracted standalone directory:

```sh
./testfiles/test-kbc-possessive-paradigms.sh
```

The same script also works when copied to the GrammYEP repository's
`testfiles/` directory; run it from the repository root as above. It detects
GF sources under `grammar/`. If you are already in `testfiles/`, run
`./test-kbc-possessive-paradigms.sh` instead.

If GF is not on `PATH`, set `GF` to its executable path:

```sh
GF="$HOME/.ghcup/bin/gf" ./testfiles/test-kbc-possessive-paradigms.sh
```

The script builds a clean temporary copy with `gf -make`, checks the C-, V-, i-initial, and n-initial paradigm tables, verifies 2SG/2PL and 3SG/3PL syncretism while
retaining separate parameter labels, and checks parsing of `iGeladi`,
`liGeladi`, `João liGeladi`, and `liGeladi João`.

`Milk` is a bound pluralia tantum with a vowel-initial root. Its entry uses
`kbcNounPluralOnlyV KbcBound "otiidi"`; the possessor class and number defect
are independent inputs. `KbcBound` blocks unpossessed forms, and the pluralia
tantum restriction blocks singular forms. The constructor delegates plural
possessive forms to `kbcPossessiveV`, with the lemma supplied as both bases. The test checks `yotiidi`,
`Gadotiidi`, `lotiidi`, and `Godotiidi`, including the 2nd- and 3rd-person
number syncretisms.

`House` and `Picture` are bound roots, so both use
`kbcNounIInitial KbcBound`, reusing the same I-initial possessive paradigm as
other nouns while suppressing unpossessed noun forms. The roots are *-iGeladi*
and *-iwigo*. Their 1SG forms result from coalescence (*i+iGeladi* →
*iGeladi*; *i+iwigo* → *iwigo*); the same paradigm generates
*GadiGeladi*, *liGeladi*, and *GodiGeladi* for House.


The updated XFST inventory provides the same bound-root classification for
House, Head, Canoe, Food, Knife, Wife, Husband, Word, Picture, People
(`Community` in the current abstract lexicon), Son, Daughter, Hook, Brother,
Path, and Milk. It checks that *nioxoa* and its explicit plural base *nioxoadipi*
receive the 3rd-person forms without *l-* or epenthetic *i*. Sister (`niwaalo`) has no corresponding abstract lexeme in the
current `Cont.gf` and is therefore not yet mapped. The
constructor records this shared lexical property once per entry; it does not
create separate bound-root operations for each onset class. `River` is
`KbcOptional`, following the user's diagnostic that *weiigi* can occur
unpossessed. The forthcoming `n-`/`ni-` neutral-possessor forms are not part of
this revision.
