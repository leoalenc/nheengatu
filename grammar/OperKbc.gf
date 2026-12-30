-- GrammYEP Kadiweu operations.
-- This initial version makes unattested forms visible as TODO strings.
resource OperKbc = open Oper, Prelude in {
  flags coding=utf8 ;

  -- Griffiths & Griffiths (1976:337), Quadro 1, distinguish possessor
  -- person and number in the interlanguage. Their 3SG and 3PL prefixes are
  -- syncretic (li-/l-), so Kadiwéu maps both values to the same noun forms.
  param KBC_PFORM = KbcP1Sg | KbcP2Sg | KbcP3Sg | KbcP1Pl | KbcP2Pl | KbcP3Pl ;
  param KbcDeixis = Unmarked | Proximal ;
  param KBC_GENDER = KbcMasc | KbcFem | KbcGenderUnknown ;
  -- A classifier is a number- and gender-indexed determiner paradigm. Keeping
  -- it on the NP lets us add classifier meanings without changing noun entries.

  -- Possessor requirement is lexical and independent of prefix allomorphy.
  param KBC_POSSESSIBILITY = KbcBound | KbcOptional ;

  oper
    KbcClassifier : Type = {root : Str ; forms : KbcDeixis => Number => KBC_GENDER => Str} ;

    KBC_KIND : Type = {
      allowDetPsor : Str ;
      s : Number => Str ;
      poss : Number => KBC_PFORM => Str ;
      g : KBC_GENDER
    } ;
    KBC_NONDEITIC : Type = {
      s : Str ; n : Number ; det : Str ; psorS : Str ; class : KbcClassifier ;
      poss : Number => KBC_PFORM => Str ;
      g : KBC_GENDER
    } ;
    KBC_POSSKIND : Type = {s : Number => Str ; g : KBC_GENDER} ;
    KBC_ITEM : Type = {s : Str ; n : Number ; p : Person} ;
    KBC_PSOR : Type = {s : Str ; n : Number} ;
    KBC_POSSPRO : Type = {s : Str ; n : Number ; p : Person ; pf : KBC_PFORM} ;
    KBC_QUAL : Type = {s : Number => Person => Str ; attr : Str} ;
    KBC_STATE : Type = {s : Number => Person => Str ; l : Level} ;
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

    -- These helpers realize one stem, while kbcNounAuto supplies the lemma
    -- and the separately specified plural base.
    kbcPossessiveC : Str -> KBC_PFORM => Str =
      \stem -> table {
        KbcP1Sg => "i" + stem ;
        KbcP2Sg => "Ga" + stem ; KbcP2Pl => "Ga" + stem ;
        KbcP3Sg => kbcThirdPersonC stem ; KbcP3Pl => kbcThirdPersonC stem ;
        KbcP1Pl => "Go" + stem
      } ;

    kbcPossessiveV : Str -> KBC_PFORM => Str =
      \stem -> table {
        KbcP1Sg => "y" + stem ;
        KbcP2Sg => "Gad" + stem ; KbcP2Pl => "Gad" + stem ;
        KbcP3Sg => "l" + stem ; KbcP3Pl => "l" + stem ;
        KbcP1Pl => "God" + stem
      } ;

    -- With an i-initial root, 1SG i- coalesces with the root-initial i.
    kbcPossessiveIInitial : Str -> KBC_PFORM => Str =
      \stem -> table {
        KbcP1Sg => stem ;
        KbcP2Sg => "Gad" + stem ; KbcP2Pl => "Gad" + stem ;
        KbcP3Sg => "l" + stem ; KbcP3Pl => "l" + stem ;
        KbcP1Pl => "God" + stem
      } ;

    -- Free nouns follow Griffiths (2002:338), Quadro 2. Before a
    -- consonant-initial root their prefixes are ini-, Gani-, ni-, Goni-;
    -- before a vowel-initial root they are in-, Gan-, n-, Gon-. The treebank
    -- segments surface niweiigi as n + weiigi (MGloss=Ant-lake): the i is
    -- supplied by morphophonology and is not part of that segmentation.
    kbcFreePossessiveC : Str -> KBC_PFORM => Str =
      \stem -> table {
        KbcP1Sg => "ini" + stem ;
        KbcP2Sg => "Gani" + stem ; KbcP2Pl => "Gani" + stem ;
        KbcP3Sg => "ni" + stem ; KbcP3Pl => "ni" + stem ;
        KbcP1Pl => "Goni" + stem
      } ;

    kbcFreePossessiveV : Str -> KBC_PFORM => Str =
      \stem -> table {
        KbcP1Sg => "in" + stem ;
        KbcP2Sg => "Gan" + stem ; KbcP2Pl => "Gan" + stem ;
        KbcP3Sg => "n" + stem ; KbcP3Pl => "n" + stem ;
        KbcP1Pl => "Gon" + stem
      } ;

    kbcFreePossessiveFor : Str -> KBC_PFORM => Str =
      \stem -> case stem of {
        -- Class II: n + n coalesces. The resulting n-initial base already
        -- has the expected i-, Ga-, zero and Go- forms (Sandalo 1995,
        -- pp. 56-59 for person marking, consultant analysis for n + n).
        "n" + rest => kbcPossessiveC stem ;
        "a" + rest => kbcFreePossessiveV stem ;
        "e" + rest => kbcFreePossessiveV stem ;
        "i" + rest => kbcFreePossessiveV stem ;
        "o" + rest => kbcFreePossessiveV stem ;
        "u" + rest => kbcFreePossessiveV stem ;
        _ => kbcFreePossessiveC stem
      } ;

    -- N-prefixed forms let a bound root occur as a free nominal. The same
    -- onset-sensitive n/ni allomorphy applies to singular and plural bases:
    -- n before vowels and ni before consonants (e.g. iwigo -> niwigo;
    -- watece -> niwatece).
    kbcNPrefixForm : Str -> Str =
      \stem -> case stem of {
        "a" + rest => "n" + stem ;
        "e" + rest => "n" + stem ;
        "i" + rest => "n" + stem ;
        "o" + rest => "n" + stem ;
        "u" + rest => "n" + stem ;
        _ => "ni" + stem
      } ;

    -- Select prefix allomorphy from the stem's first segment. The project
    -- orthography's vowel inventory follows the XFST script (a, e, i, o, u);
    -- i-initial stems have a separate 1SG coalescence rule. The fallback is
    -- consonant-initial, including n-initial third-person deletion.
    kbcPossessiveFor : Str -> KBC_PFORM => Str =
      \stem -> case stem of {
        "i" + rest => kbcPossessiveIInitial stem ;
        "a" + rest => kbcPossessiveV stem ;
        "e" + rest => kbcPossessiveV stem ;
        "o" + rest => kbcPossessiveV stem ;
        "u" + rest => kbcPossessiveV stem ;
        _ => kbcPossessiveC stem
      } ;

    -- Bound roots cannot surface bare, but their n-prefixed forms are
    -- licensed as free nominals. Optional roots retain the unprefixed forms.
    kbcBareNounForms : KBC_POSSESSIBILITY -> Str -> Str -> Number => Str =
      \class,lemma,plural -> case class of {
        KbcBound => table {Sg => kbcNPrefixForm lemma ; Pl => kbcNPrefixForm plural} ;
        KbcOptional => table {Sg => lemma ; Pl => plural}
      } ;

    -- Shared constructor for regular and lexically exceptional paradigms.
    -- Possibility class, lemma/plural forms, and gender are independent.
    kbcNounWithPossessive : KBC_POSSESSIBILITY -> Str -> Str -> KBC_GENDER -> (Str -> KBC_PFORM => Str) -> KBC_KIND =
      \class,lemma,plural,gender,paradigm -> {
        s = kbcBareNounForms class lemma plural ;
        poss = table {
          Sg => paradigm lemma ;
          Pl => paradigm plural
        } ;
        allowDetPsor = [] ; g = gender
      } ;

    -- General smart noun constructor. Onset is inferred separately for the
    -- lemma and explicit plural form; lexemes with a non-default series may
    -- use kbcNounWithPossessive and supply their own paradigm selector.
    kbcNounAuto : KBC_POSSESSIBILITY -> Str -> Str -> KBC_GENDER -> KBC_KIND =
      \class,lemma,plural,gender -> case class of {
        KbcBound => kbcNounWithPossessive class lemma plural gender kbcPossessiveFor ;
        KbcOptional => kbcNounWithPossessive class lemma plural gender kbcFreePossessiveFor
      } ;

    -- Convenience metaparadigms fix only possession class and gender.
    -- Number remains explicit and onset-sensitive realization is automatic.
    kbcBoundMasc : Str -> Str -> KBC_KIND =
      \lemma,plural -> kbcNounAuto KbcBound lemma plural KbcMasc ;
    kbcBoundFem : Str -> Str -> KBC_KIND =
      \lemma,plural -> kbcNounAuto KbcBound lemma plural KbcFem ;
    kbcFreeMasc : Str -> Str -> KBC_KIND =
      \lemma,plural -> kbcNounAuto KbcOptional lemma plural KbcMasc ;
    kbcFreeFem : Str -> Str -> KBC_KIND =
      \lemma,plural -> kbcNounAuto KbcOptional lemma plural KbcFem ;
    -- Pluralia tantum with an explicit bound/optional class. The root is the
    -- plural base; onset allomorphy is selected by kbcPossessiveFor. Only
    -- plural possessive cells exist, and gender is unknown because agreement
    -- is neutralized in the plural.
    kbcNounPluralOnly : KBC_POSSESSIBILITY -> Str -> KBC_KIND =
      \class,root -> {
        -- Number defect and possessor requirement are separate properties:
        -- Pluralia tantum lack singular forms. Bound pluralia use the
        -- n-prefixed plural form as a free nominal; optional ones may be bare.
        s = case class of {
          KbcBound => table {Sg => kbcNoForm ; Pl => kbcNPrefixForm root} ;
          KbcOptional => table {Sg => kbcNoForm ; Pl => root}
        } ;
        poss = table {
          Sg => table {
            KbcP1Sg => kbcNoForm ; KbcP2Sg => kbcNoForm ; KbcP3Sg => kbcNoForm ;
            KbcP1Pl => kbcNoForm ; KbcP2Pl => kbcNoForm ; KbcP3Pl => kbcNoForm
          } ;
          Pl => kbcPossessiveFor root
        } ;
        allowDetPsor = [] ; g = KbcGenderUnknown
      } ;

    -- Legacy constructor for nouns whose possessive forms are entered
    -- individually. Entries with a regular prefix paradigm should use one
    -- of kbcBoundMasc/kbcBoundFem or the generic kbcNounAuto constructor instead.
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
        allowDetPsor = [] ; g = KbcGenderUnknown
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
      \name -> (kbcNoun KbcOptional name nonExist "TODO_NAME_P1_SG" "TODO_NAME_P3_SG"
        "TODO_NAME_P1_PL" "TODO_NAME_P3_PL") ** {allowDetPsor = nonExist} ;

    -- Fixed legacy forms can be represented as a degenerate classifier table.
    kbcFixedClassifier : Str -> KbcClassifier =
      \form -> {root = nonExist ; forms = table {_ => table {_ => table {_ => form}}}} ;

    -- A single plural for both genders. Full proximal spelling comes first.
    kbcRootClassifier : Str -> Str -> KbcClassifier =
      \r,pl -> {root = r ; forms = table {
        Unmarked => table {
          Sg => table {KbcMasc => "i"+r ; KbcFem => "a"+r ; _ => variants {"i"+r ; "a"+r}} ;
          Pl => table {_ => pl}
        } ;
        Proximal => table {
          Sg => table {
            KbcMasc => variants {"niGi"+r ; "nGi"+r} ;
            KbcFem => variants {"naGa"+r ; "nGa"+r} ;
            _ => variants {"niGi"+r ; "naGa"+r ; "nGi"+r ; "nGa"+r}
          } ;
          Pl => table {_ => variants {"niG"+pl ; "nG"+pl}}
        }
      }} ;

    kbcStandingClassifier : KbcClassifier = kbcRootClassifier "da" "idoa" ;
    kbcSittingClassifier : KbcClassifier = kbcRootClassifier "ni" "iniwa" ;
    kbcComingClassifier : KbcClassifier = kbcRootClassifier "na" "inoa" ;
    kbcLyingClassifier : KbcClassifier = kbcRootClassifier "di" "idiwa" ;
    kbcGoingAwayClassifier : KbcClassifier = kbcRootClassifier "jo" "ijoa" ;
    kbcAbsentClassifier : KbcClassifier = kbcRootClassifier "ca" "icoa" ;

    kbcDeterminer : Number -> Str -> KBC_KIND -> KBC_NONDEITIC =
      \n,d,k -> {
        s = d ++ k.s ! n ; n = n ; det = d ; psorS = nonExist ; class = kbcFixedClassifier d ;
        poss = k.poss ; g = k.g
      } ;

    kbcClassifierDeterminer : KbcDeixis -> Number -> KbcClassifier -> KBC_KIND -> KBC_NONDEITIC =
      \dx,n,class,k -> {
        s = class.forms ! dx ! n ! k.g ++ k.s ! n ; n = n ;
        psorS = k.allowDetPsor ++ class.forms ! dx ! n ! k.g ++ k.s ! n ;
        det = class.forms ! dx ! n ! k.g ; class = class ; poss = k.poss ; g = k.g
      } ;

    kbcPossessum : KBC_NONDEITIC -> Number -> Person -> Str =
      \np,n,pers -> np.poss ! n ! kbcPossForm Sg pers ;

    kbcPossessumWithPossessorNumber : KBC_NONDEITIC -> Number -> Number -> Person -> Str =
      \np,n,possessorNumber,p -> np.poss ! n ! kbcPossForm possessorNumber p ;

    kbcAsKind : KBC_POSSKIND -> KBC_KIND =
      \pk -> {
        s = pk.s ;
        allowDetPsor = [] ; g = pk.g ;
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

    -- Keep attributive realization independent of predicate agreement.
    -- The six principal forms follow Oper.mkIrrVerb (SG then PL, P1..P3).
    kbcPredicate : (_,_,_,_,_,_,_ : Str) -> KBC_QUAL =
      \attrForm,s1,s2,s3,p1,p2,p3 -> {
        attr = attrForm ; s = mkIrrVerb s1 s2 s3 p1 p2 p3
      } ;

    kbcQuality : Str -> KBC_QUAL =
      \form -> {attr = form ; s = table {_ => table {
        P3 => form ; _ => "TODO_AGREEMENT" ++ form
      }}} ;

    kbcLocation : Str -> KBC_LOCATION = \form -> {s = form} ;
}
