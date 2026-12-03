-- GrammYEP Kadiweu operations.
-- This initial version makes unattested forms visible as TODO strings.
resource OperKbc = open Oper, Prelude in {
  flags coding=utf8 ;

  -- Griffiths & Griffiths (1976:337), Quadro 1, distinguish possessor
  -- person and number in the interlanguage. Their 3SG and 3PL prefixes are
  -- syncretic (li-/l-), so Kadiwéu maps both values to the same noun forms.
  param KBC_PFORM = KbcP1Sg | KbcP2Sg | KbcP3Sg | KbcP1Pl | KbcP2Pl | KbcP3Pl ;

  oper
    KBC_KIND : Type = {
      s : Number => Str ;
      poss : Number => KBC_PFORM => Str
    } ;
    KBC_NONDEITIC : Type = {
      s : Str ; n : Number ; det : Str ;
      poss : Number => KBC_PFORM => Str
    } ;
    KBC_POSSKIND : Type = {s : Number => Str} ;
    KBC_ITEM : Type = {s : Str ; n : Number ; p : Person} ;
    KBC_PSOR : Type = {s : Str ; n : Number} ;
    KBC_POSSPRO : Type = {s : Str ; n : Number ; p : Person ; pf : KBC_PFORM} ;
    KBC_QUAL : Type = {s : Number => Person => Str} ;
    KBC_STATE : Type = KBC_QUAL ** {l : Level} ;
    KBC_LOCATION : Type = {s : Str} ;
    KBC_NUM : Type = {s : Str ; n : Number} ;

    -- All forms are supplied as whole strings. In particular, no runtime
    -- prefix + stem concatenation is used for inflected noun forms.
    kbcNoun : Str -> Str -> Str -> Str -> Str -> Str -> KBC_KIND =
      \sg,pl,p1sg,p3sg,p1pl,p3pl -> {
        s = table {Sg => sg ; Pl => pl} ;
        poss = table {
          Sg => table {
            KbcP1Sg => p1sg ; KbcP2Sg => "TODO_P2_SG" ; KbcP3Sg => p3sg ;
            KbcP1Pl => "TODO_OUR_SG_NOUN" ; KbcP2Pl => "TODO_YOUR_PL_SG_NOUN" ; KbcP3Pl => p3sg
          } ;
          Pl => table {
            KbcP1Sg => p1pl ; KbcP2Sg => "TODO_P2_PL" ; KbcP3Sg => p3pl ;
            KbcP1Pl => "TODO_OUR_PL_NOUN" ; KbcP2Pl => "TODO_YOUR_PL_PL_NOUN" ; KbcP3Pl => p3pl
          }
        }
      } ;

    kbcPossForm : Number -> Person -> KBC_PFORM = \n,p -> case n of {
      Sg => case p of {P1 => KbcP1Sg ; P2 => KbcP2Sg ; P3 => KbcP3Sg} ;
      Pl => case p of {P1 => KbcP1Pl ; P2 => KbcP2Pl ; P3 => KbcP3Pl}
    } ;

    kbcMissingNoun : KBC_KIND =
      kbcNoun "TODO_NOUN" "TODO_NOUN_PL" "TODO_P1_SG" "TODO_P3_SG" "TODO_P1_PL" "TODO_P3_PL" ;

    -- Proper names are singular-only in this grammar. `nonExist` prevents
    -- the parser/generator from treating a name as a plural noun.
    properNameKbc : Str -> KBC_KIND =
      \name -> kbcNoun name nonExist "TODO_NAME_P1_SG" "TODO_NAME_P3_SG"
        "TODO_NAME_P1_PL" "TODO_NAME_P3_PL" ;

    kbcDeterminer : Number -> Str -> KBC_KIND -> KBC_NONDEITIC =
      \n,d,k -> {
        s = d ++ k.s ! n ; n = n ; det = d ; poss = k.poss
      } ;

    kbcPossessum : KBC_NONDEITIC -> Number -> Person -> Str =
      \np,n,pers -> np.poss ! n ! kbcPossForm Sg pers ;

    kbcPossessumWithPossessorNumber : KBC_NONDEITIC -> Number -> Number -> Person -> Str =
      \np,n,possessorNumber,p -> np.poss ! n ! kbcPossForm possessorNumber p ;

    kbcAsKind : KBC_POSSKIND -> KBC_KIND =
      \pk -> {
        s = pk.s ;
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
