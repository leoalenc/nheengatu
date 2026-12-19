-- GrammYEP - a multilingual computational grammar for Nheengatu, English, and Portuguese
-- (c) 2020 Leonel Figueiredo de Alencar
-- Licensed under the terms of the GNU Lesser General Public License, version 2.1
-- See LICENSE or visit the URL
-- https://www.gnu.org/licenses/old-licenses/lgpl-2.1.en.html

concrete GraYrl of Lex = open Oper, OperYrl in {
 flags coding=utf8 ;
  lincat
    Comment, Polarity = EXPR ;
    Kind = KIND_YRL ;
    SimpleKind = SIMPLEKIND ;
    Quality = QUAL_YRL ;
    Property = PROPERTY ;
    Location = LOCATION ;
    State = STATE_YRL ;
    Item = ITEM_YRL ;
    Psor = DEF_ITEM_YRL ;
    Deitic = ITEM_YRL ;
    NonDeitic = NONVAR_YRL ;
    PossPro = POSSPRO ;
    PossKind = POSSKIND ;
    Num = DEF ;
    Classifier = {s : Str} ;

  lin
    Pred pol item st = let f: FORM = item.s ! st.c ! st.l ;  pred: Str = YrlCopula item.n item.p st.l st.c (st.s ! item.n ! item.p) st.v st.nc pol.s in
     {s= f ! Nom ! NCI ++ pred } ;
    StageLevelState qual = {s= qual.s ; l= Stage; c=qual.c ; v=qual.v ; nc = qual.nc} ;
    IndLevelState qual = {s= qual.s; l= Ind; c=qual.c ; v=qual.v;  nc = qual.nc} ;
    mkItemDeitic var = mkItemYrl var;
    mkItemNonDeitic nonvar =  mkItemYrl nonvar ;
    ProxClassifierSG classifier kind = withClassifier classifier.s (detYrl Sg "kwá" kind) ;
    ClassifierSG classifier kind = withClassifier classifier.s (detYrl Sg "" kind) ;
    -- Keep the two placements of -itá paired with the correct noun form.
    ProxClassifierPL classifier kind = variants {
      (withClassifier classifier.s (detYrl Sg "kwá-itá" kind)) ** {n = Pl} ;
      withClassifier classifier.s (detYrl Pl "kwá" kind)
    } ;
    ClassifierPL classifier kind = withClassifier classifier.s (detYrl Pl "" kind) ;
    Standing = {s = []} ;
    Sitting = {s = []} ;
    Coming = {s = []} ;
    Lying = {s = []} ;
    GoingAway = {s = []} ;
    Absent = {s = []} ;
    mkKind sk = mkKindYrl sk ;
    mkKind_ pk = mkKindYrl_ pk ;
    mkPropLoc loc = mkPropYrl loc ;
    mkPropQual qual = mkPropYrl qual ;
    Here = mkAdvLoc "iké" ;
    There = mkAdvLoc "ape" ;
    On = mkLocYrl "upé" ;
    In = mkLocYrl ("upé"|"pupé"|"kwara upé") ;
    With = mkLocYrl "irumu" ;
    Near = mkLocYrl "ruakí" NCS ;
    mkPsorNP np = {s = np.s.dem ++ np.s.head ! NAbs ; n = np.n ; p = P3 ; pf = NSG3} ;
    mkPsor df sk = detYrl df sk ;
    mkPsor_ df pk = detYrl df.s df.n pk ;
    Yes = {s=""};
    No = {s= "ti" } ;
    SG = {s = "" ; n= Sg};
    PL = {s = "" ; n= Pl};
    TheSG = detYrl Sg "" ;
    ThePL = detYrl Pl "" ;
    This  = detYrl Sg "kwá" ;
    That  = detYrl Sg "nhaã" ;
    These = detYrl "kwá" ;
    Those = detYrl "nhaã" ;
    He =  pronYrl Sg P3 "aé" ;
    She =  pronYrl Sg P3 "aé" ;
    It =  pronYrl Sg P3 "aé" ;
    They = pronYrl Pl P3 "aintá" ;
    We = pronYrl Pl P1 "yandé" ;
    I = pronYrl Sg P1 "ixé" ;
    YouSG = pronYrl Sg P2 "indé" ;
    YouPL = pronYrl Pl P2 "penhẽ" ;
    My = mkPossPron Sg P1;
    Our = mkPossPron Pl P1;
    YourSG = mkPossPron Sg P2;
    YourPL = mkPossPron Pl P2;
    His = mkPossPron Sg P3;
    Her = mkPossPron Sg P3;
    Its = mkPossPron Sg P3;
    Their = mkPossPron Pl P3;

    Mod quality kind = let adjForm: Str = quality.s ! Sg ! P3 in
      {s = \\n,nf => adjForm ++ kind.s ! n ! nf | kind.s ! n ! nf ++ adjForm } ;

	Poss psor psum = let psorForm : Str = psor.s in {s = \\c,l,cs,nc => (psum.s).dem ++  psorForm ++ (psum.s).head ! NRel psor.pf ; n = psum.n; p = P3 ; pos = Noun  } ;
    	Poss_ psor psum = let singForm: Str = psum.s ! Sg ! NRel psor.pf; plForm: Str = psum.s ! Pl ! NRel psor.pf; psorForm: Str = psor.s ! psum.nc in {s = table {Sg => psorForm ++ singForm; Pl => psorForm ++ plForm} ; pf = NSG3  } ;


-- TODO: adapt the following to new type system
    Very adj = {s = \\num,pers => adj.s ! num ! pers ++ "retana"; c=adj.c ; v = adj.v ; nc = adj.nc} ;


Alive = adjYrl "rikwé" NCS;
Ant = regNounYrl "tukandira";
Antonio = properNameYrl "Antônio";
John = properNameYrl "João";
Beak = regNounYrl "tĩ";
Beautiful = adjYrl "puranga" C1;
Bird = regNounYrl "wirá";
Blood = RelPrefNoun "tuwí";
Boy = regNounYrl "kurumĩ";
Branch = RelPrefNoun "sakanga";
Brother_Of_Woman = regNounYrl "kiwira";
Canoe = regNounYrl "igara";
Cheap = adjYrl "sepiasuíma" C1;
Child = regNounYrl "taína";
City = regNounYrl "tawa";
Community = RelPrefNoun "tendawa";
Delicious = adjYrl "sé" C1;
Dirty = adjYrl "kiá" C2;
Door = RelPrefNoun "ukena";
Dove = regNounYrl "pikasú";
Cow = regNounYrl "tapiira-kunhã";
Egg = RelPrefNoun "supiá";
Expensive = adjYrl "sepiasú" C1;
Fish = regNounYrl "pirá";
Food = RelPrefNoun "timbiú" "ximbiú";
Good = adjYrl "katú" C2;
Grandfather = RelPrefNoun "samunha";
Happy = adjYrl "rurí" NCS;
Hard = adjYrl "santá" C1;
Heavy = adjYrl "pusé" C2;
Hog_Plum = regNounYrl "taperiwá";
Hook = regNounYrl "pindá";
Hot = adjYrl "rakú" NCS;
House = RelPrefNoun "uka";
Husband = regNounYrl "mena";
Joanna = properNameYrl "Joana";
Knife = regNounYrl "kisé";
Language = regNounYrl "nheenga";
Life = RelPrefNoun "sikwé";
Man = regNounYrl "apigawa";
Maria = properNameYrl "Maria";
Milk = regNounYrl ("kambí"|"kambí-yukisé");
Nest = RelPrefNoun "taití";
New = adjYrl "pisasú" C1;
Path = RelPrefNoun "pé";
Pedro = properNameYrl "Pedro";
Picture = RelPrefNoun "sangawa";
Pit = RelPrefNoun "taínha";
Pumpkin = regNounYrl "yurumú";
Red = adjYrl "piranga" C1;
River = regNounYrl ("paranã"|"paraná");
Round = adjYrl "apuã" C2;
Seed = RelPrefNoun "taínha";
Son_Of_Woman = regNounYrl ("mimbira"|"mbira" | "membira");
Son_Of_Man = RelPrefNoun "taíra" "taíra";
Daughter_Of_Woman = regNounYrl ("mimbira"|"mbira" | "membira");
Daughter_Of_Man = RelPrefNoun "tayera" "tayera";
Stone = regNounYrl "itá";
Street = RelPrefNoun "pé";
Strong = adjYrl "kirimbawa" C1;
Tapioca_Cake = regNounYrl "meyú";
Toucan = regNounYrl "tukana";
Tree = regNounYrl "mirá";
Water = regNounYrl "ií";
Wife = RelPrefNoun "simirikú" ("simirikú"|"ximirikú");
Woman = regNounYrl "kunhã";
Word = regNounYrl "nheenga";


  oper
    -- Keep the silent classifier in the parse so GF reconstructs its root.
    withClassifier : Str -> NONVAR_YRL -> NONVAR_YRL =
      \marker,np -> np ** {s = np.s ** {dem = marker ++ np.s.dem}} ;
}
