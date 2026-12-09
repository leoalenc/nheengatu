-- GrammYEP Kadiweu operations.
-- This initial version makes unattested forms visible as TODO strings.
resource OperKbc = open Oper, Prelude in {
  flags coding=utf8 ;

  -- Griffiths & Griffiths (1976:337), Quadro 1, distinguish possessor
  -- person and number in the interlanguage. Their 3SG and 3PL prefixes are
  -- syncretic (li-/l-), so Kadiwéu maps both values to the same noun forms.
  param KBC_PFORM = KbcP1Sg | KbcP2Sg | KbcP3Sg | KbcP1Pl | KbcP2Pl | KbcP3Pl ;
  param KBC_GENDER = KbcMasc | KbcFem | KbcGenderUnknown ;
  -- Possessor requirement is lexical and independent of prefix allomorphy.
  param KBC_POSSESSIBILITY = KbcBound | KbcOptional ;

  oper
    KBC_KIND : Type = {
      s : Number => Str ;
      poss : Number => KBC_PFORM => Str ;
      g : KBC_GENDER
    } ;
    KBC_NONDEITIC : Type = {
      s : Str ; n : Number ; det : Str ;
      poss : Number => KBC_PFORM => Str ;
      g : KBC_GENDER
    } ;
    KBC_POSSKIND : Type = {s : Number => Str ; g : KBC_GENDER} ;
    KBC_POSSESSIVE_FORMS : Type = {poss : Number => KBC_PFORM => Str} ;
    KBC_ITEM : Type = {s : Str ; n : Number ; p : Person} ;
    KBC_PSOR : Type = {s : Str ; n : Number} ;
    KBC_POSSPRO : Type = {s : Str ; n : Number ; p : Person ; pf : KBC_PFORM} ;
    KBC_QUAL : Type = {s : Number => Person => Str} ;
    KBC_STATE : Type = KBC_QUAL ** {l : Level} ;
    KBC_LOCATION : Type = {s : Str} ;
    KBC_NUM : Type = {s : Str ; n : Number} ;
    -- A form that is absent from a defective paradigm, including singular
    -- forms of pluralia tantum nouns.
    kbcNoForm : Str = nonExist ;

    -- In XFST, a third-person l- prefix deletes before an n-initial root,
    -- rather than taking the general li- allomorph used before consonants:
    -- l^nioxoa -> nioxoa. This test is restricted to the C-initial paradigm;
    -- vowel- and i-initial stems keep their separate prefix behavior.
    kbcThirdPersonC : Str -> Str =
      \stem -> case stem of {
        "n" + rest => stem ;
        _ => "li" + stem
      } ;

    -- Possessive realization helpers. They take the same lemma and plural
    -- form that the noun constructor receives; noun entries must not repeat
    -- these two forms in a nested operation.
    kbcPossessiveC : Str -> Str -> KBC_POSSESSIVE_FORMS =
      \sgBase,plBase -> {
        poss = table {
          Sg => table {
            KbcP1Sg => "i" + sgBase ;
            KbcP2Sg => "Ga" + sgBase ; KbcP2Pl => "Ga" + sgBase ;
            KbcP3Sg => kbcThirdPersonC sgBase ; KbcP3Pl => kbcThirdPersonC sgBase ;
            KbcP1Pl => "Go" + sgBase
          } ;
          Pl => table {
            KbcP1Sg => "i" + plBase ;
            KbcP2Sg => "Ga" + plBase ; KbcP2Pl => "Ga" + plBase ;
            KbcP3Sg => kbcThirdPersonC plBase ; KbcP3Pl => kbcThirdPersonC plBase ;
            KbcP1Pl => "Go" + plBase
          }
        }
      } ;

    kbcPossessiveV : Str -> Str -> KBC_POSSESSIVE_FORMS =
      \sgBase,plBase -> {
        poss = table {
          Sg => table {
            KbcP1Sg => "y" + sgBase ;
            KbcP2Sg => "Gad" + sgBase ; KbcP2Pl => "Gad" + sgBase ;
            KbcP3Sg => "l" + sgBase ; KbcP3Pl => "l" + sgBase ;
            KbcP1Pl => "God" + sgBase
          } ;
          Pl => table {
            KbcP1Sg => "y" + plBase ;
            KbcP2Sg => "Gad" + plBase ; KbcP2Pl => "Gad" + plBase ;
            KbcP3Sg => "l" + plBase ; KbcP3Pl => "l" + plBase ;
            KbcP1Pl => "God" + plBase
          }
        }
      } ;

    -- Griffiths (2002:85) records iwigo 'my spirit', liwigo 'his/her
    -- spirit', and Godiwigo 'our spirit'. The root is iwigo. The 1SG prefix
    -- i- coalesces with the root-initial i; other prefixes remain visible.
    kbcPossessiveIInitial : Str -> Str -> KBC_POSSESSIVE_FORMS =
      \sgBase,plBase -> {
        poss = table {
          Sg => table {
            KbcP1Sg => sgBase ;
            KbcP2Sg => "Gad" + sgBase ; KbcP2Pl => "Gad" + sgBase ;
            KbcP3Sg => "l" + sgBase ; KbcP3Pl => "l" + sgBase ;
            KbcP1Pl => "God" + sgBase
          } ;
          Pl => table {
            KbcP1Sg => plBase ;
            KbcP2Sg => "Gad" + plBase ; KbcP2Pl => "Gad" + plBase ;
            KbcP3Sg => "l" + plBase ; KbcP3Pl => "l" + plBase ;
            KbcP1Pl => "God" + plBase
          }
        }
      } ;

    kbcBareNounForms : KBC_POSSESSIBILITY -> Str -> Str -> Number => Str =
      \class,lemma,plural -> case class of {
        KbcBound => table {Sg => kbcNoForm ; Pl => kbcNoForm} ;
        KbcOptional => table {Sg => lemma ; Pl => plural}
      } ;

    kbcNounWithParadigm : KBC_POSSESSIBILITY -> Str -> Str -> (Str -> Str -> KBC_POSSESSIVE_FORMS) -> KBC_GENDER -> KBC_KIND =
      \class,lemma,plural,paradigm,gender -> {
        s = kbcBareNounForms class lemma plural ;
        poss = (paradigm lemma plural).poss ;
        g = gender
      } ;

    -- Smart noun paradigms take exactly the GF lemma, its explicit plural,
    -- and gender. The onset-class-specific helper applies to those same two
    -- forms, so lexical entries do not duplicate paradigm bases.
    kbcNounC : KBC_POSSESSIBILITY -> Str -> Str -> KBC_GENDER -> KBC_KIND =
      \class,lemma,plural,gender -> kbcNounWithParadigm class lemma plural kbcPossessiveC gender ;
    kbcNounV : KBC_POSSESSIBILITY -> Str -> Str -> KBC_GENDER -> KBC_KIND =
      \class,lemma,plural,gender -> kbcNounWithParadigm class lemma plural kbcPossessiveV gender ;
    kbcNounIInitial : KBC_POSSESSIBILITY -> Str -> Str -> KBC_GENDER -> KBC_KIND =
      \class,lemma,plural,gender -> kbcNounWithParadigm class lemma plural kbcPossessiveIInitial gender ;

    -- Pluralia tantum whose plural possessive forms follow the regular
    -- vowel-initial paradigm. The same root is passed as both bases because
    -- this noun has no separate singular and plural stems. Only the plural
    -- possessed-noun cells are available; singular and unpossessed forms are
    -- absent. Gender remains unspecified because agreement is neutralized.
    kbcNounPluralOnlyV : KBC_POSSESSIBILITY -> Str -> KBC_KIND =
      \class,root -> {
        -- Number defect and possessor requirement are separate properties:
        -- pluralia tantum lack singular forms; bound nouns also lack bare
        -- forms. An optional-possession pluralia tantum may occur bare plural.
        s = case class of {
          KbcBound => table {Sg => kbcNoForm ; Pl => kbcNoForm} ;
          KbcOptional => table {Sg => kbcNoForm ; Pl => root}
        } ;
        poss = table {
          Sg => table {
            KbcP1Sg => kbcNoForm ; KbcP2Sg => kbcNoForm ; KbcP3Sg => kbcNoForm ;
            KbcP1Pl => kbcNoForm ; KbcP2Pl => kbcNoForm ; KbcP3Pl => kbcNoForm
          } ;
          Pl => (kbcPossessiveV root root).poss ! Pl
        } ;
        g = KbcGenderUnknown
      } ;

    -- Legacy constructor for nouns whose possessive forms are entered
    -- individually. Entries with a regular prefix paradigm should use one
    -- of kbcNounC, kbcNounV, or kbcNounIInitial instead.
    kbcNoun : KBC_POSSESSIBILITY -> Str -> Str -> Str -> Str -> Str -> Str -> KBC_KIND =
      \class,sg,pl,p1sg,p3sg,p1pl,p3pl -> {
        s = kbcBareNounForms class sg pl ;
        poss = table {
          Sg => table {
            KbcP1Sg => p1sg ; KbcP2Sg => "TODO_P2_SG" ; KbcP3Sg => p3sg ;
            KbcP1Pl => "TODO_OUR_SG_NOUN" ; KbcP2Pl => "TODO_YOUR_PL_SG_NOUN" ; KbcP3Pl => p3sg
          } ;
          Pl => table {
            KbcP1Sg => p1pl ; KbcP2Sg => "TODO_P2_PL" ; KbcP3Sg => p3pl ;
            KbcP1Pl => "TODO_OUR_PL_NOUN" ; KbcP2Pl => "TODO_YOUR_PL_PL_NOUN" ; KbcP3Pl => p3pl
          }
        } ;
        g = KbcGenderUnknown
      } ;

    kbcPossForm : Number -> Person -> KBC_PFORM = \n,p -> case n of {
      Sg => case p of {P1 => KbcP1Sg ; P2 => KbcP2Sg ; P3 => KbcP3Sg} ;
      Pl => case p of {P1 => KbcP1Pl ; P2 => KbcP2Pl ; P3 => KbcP3Pl}
    } ;

    kbcMissingNoun : KBC_KIND =
      kbcNoun KbcOptional "TODO_NOUN" "TODO_NOUN_PL" "TODO_P1_SG" "TODO_P3_SG" "TODO_P1_PL" "TODO_P3_PL" ;

    -- Proper names are singular-only in this grammar. `nonExist` prevents
    -- the parser/generator from treating a name as a plural noun.
    properNameKbc : Str -> KBC_KIND =
      \name -> kbcNoun KbcOptional name nonExist "TODO_NAME_P1_SG" "TODO_NAME_P3_SG"
        "TODO_NAME_P1_PL" "TODO_NAME_P3_PL" ;

    kbcDeterminer : Number -> Str -> KBC_KIND -> KBC_NONDEITIC =
      \n,d,k -> {
        s = d ++ k.s ! n ; n = n ; det = d ; poss = k.poss ; g = k.g
      } ;

    kbcPossessum : KBC_NONDEITIC -> Number -> Person -> Str =
      \np,n,pers -> np.poss ! n ! kbcPossForm Sg pers ;

    kbcPossessumWithPossessorNumber : KBC_NONDEITIC -> Number -> Number -> Person -> Str =
      \np,n,possessorNumber,p -> np.poss ! n ! kbcPossForm possessorNumber p ;

    kbcAsKind : KBC_POSSKIND -> KBC_KIND =
      \pk -> {
        s = pk.s ;
        g = pk.g ;
        poss = table {
          Sg => table {
            KbcP1Sg => "TODO_REPOSSESSED_SG" ; KbcP2Sg => "TODO_REPOSSESSED_SG" ;
            KbcP3Sg => "TODO_REPOSSESSED_SG" ; KbcP1Pl => "TODO_REPOSSESSED_SG_PL_POSS" ;
            KbcP2Pl => "TODO_REPOSSESSED_SG_PL_POSS" ; KbcP3Pl => "TODO_REPOSSESSED_SG_PL_POSS"
          } ;
          Pl => table {
            KbcP1Sg => "TODO_REPOSSESSED_PL" ; KbcP2Sg => "TODO_REPOSSESSED_PL" ;
            KbcP3Sg => "TODO_REPOSSESSED_PL" ; KbcP1Pl => "TODO_REPOSSESSED_PL_PL_POSS" ;
            KbcP2Pl => "TODO_REPOSSESSED_PL_PL_POSS" ; KbcP3Pl => "TODO_REPOSSESSED_PL_PL_POSS"
          }
        }
      } ;

    -- KadGrammPed attests both possessor–possessum and possessum–possessor.
    kbcPossessorPossessum : Str -> Str -> Str =
      \possessor,possessum -> possessor ++ possessum | possessum ++ possessor ;

    kbcQuality : Str -> KBC_QUAL =
      \form -> {s = table {_ => table {_ => form}}} ;

    kbcLocation : Str -> KBC_LOCATION = \form -> {s = form} ;
}
