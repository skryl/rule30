import Rule30.HiddenTileAdderCode

/-!
After the sum appears, a second symbol is generated twelve ticks
later. Nine further ticks combine this symbol with an independently
stored third bit. The finite tables include all upper continuations
and the two single-cell diagnostic changes.
-/
namespace Rule30.HiddenTile.Cascade
open Ruler (frame)

def firstWidth (t : Nat) := 31-t*16/12
def lastWidth (t : Nat) := 15-t*13/9

def first : Bool → Bool → Nat → List Nat
  | false, false, 0 => [286141381,353250245,463350725,530459589,564014021,688794565,755903429,1100884933,1225665477,1292774341,1637755845,1762536389,1829645253]
  | false, true, 0 => [286141382,353250246,463350726,530459590,564014022,688794566,755903430,1100884934,1225665478,1292774342,1637755846,1762536390,1829645254]
  | true, false, 0 => [631122885,1167993797,1704864709]
  | true, true, 0 => [631122886,1167993798,1704864710]
  | false, false, 1 => [275887158,315208758,342996022,399094838,426882102,449426486,499758134,812758070,829535286,852079670,879866934,935965750,963753014,986297398,1036629046,1070183478]
  | false, true, 1 => [275887157,315208757,342996021,399094837,426882101,449426485,499758133,812758069,829535285,852079669,879866933,935965749,963753013,986297397,1036629045,1070183477]
  | true, false, 1 => [510768182,913421366,1047639094]
  | true, true, 1 => [510768181,913421365,1047639093]
  | false, false, 2 => [4148009,37702441,88034089,126700329,138365737,189614889,206392105,227363625,255806249,306137897,356469545,395135785,406801193,458050345,474827561,524241705]
  | false, true, 2 => [4148010,37702442,88034090,126700330,138365738,189614890,206392106,227363626,255806250,306137898,356469546,395135786,406801194,458050346,474827562,524241706]
  | true, false, 2 => [30231337,164449065,298666793]
  | true, true, 2 => [30231338,164449066,298666794]
  | false, false, 3 => [2145527,6995191,14728439,40549623,48282871,58375415,60865783,74104055,79346935,102808823,115391735,127974647]
  | false, true, 3 => [2145525,6995189,14728437,40549621,48282869,58375413,60865781,74104053,79346933,102808821,115391733,127974645]
  | true, false, 3 => [20626679,87735543,121289975]
  | true, true, 3 => [20626677,87735541,121289973]
  | false, false, 4 => [3720072,5587848,5817224,8733576,10011528,18400136,28885896,30753672,37274504,39142280,39371656,42288008,43565960,51954568,55919496,63259528,64308104]
  | false, true, 4 => [3720074,5587850,5817226,8733578,10011530,18400138,28885898,30753674,37274506,39142282,39371658,42288010,43565962,51954570,55919498,63259530,64308106]
  | true, false, 4 => [15025032,31802248,48579464,65356680]
  | true, true, 4 => [15025034,31802250,48579466,65356682]
  | false, false, 5 => [2536046,2798190,3584622,4633198,6730350,6992494,11186798,14070382,15118958,16167534,19313262,19575406,21410414,23507566,23769710,24556142,27701870,30847598,31896174,32158318,32944750]
  | false, true, 5 => [2536045,2798189,3584621,4633197,6730349,6992493,11186797,14070381,15118957,16167533,19313261,19575405,21410413,23507565,23769709,24556141,27701869,30847597,31896173,32158317,32944749]
  | true, false, 5 => [2011758,10400366,18788974,27177582]
  | true, true, 5 => [2011757,10400365,18788973,27177581]
  | false, false, 6 => [610257,1396689,1920977,2707409,3493841,4018129,5590993,6115281,7688145,8212433]
  | false, true, 6 => [610258,1396690,1920978,2707410,3493842,4018130,5590994,6115282,7688146,8212434]
  | true, false, 6 => [1134545,5328849,7426001]
  | true, true, 6 => [1134546,5328850,7426002]
  | false, false, 7 => [178221,702509,1030189,1226797,1554477,1751085,2275373,2799661,3127341,3323949,3651629,3848237]
  | false, true, 7 => [178223,702511,1030191,1226799,1554479,1751087,2275375,2799663,3127343,3323951,3651631,3848239]
  | true, false, 7 => [899117,1947693,2996269,4044845]
  | true, true, 7 => [899119,1947695,2996271,4044847]
  | false, false, 8 => [214578,345650,542258,869938,1001010,1066546,1263154,1394226,1590834,1787442,1918514,2049586]
  | false, true, 8 => [214576,345648,542256,869936,1001008,1066544,1263152,1394224,1590832,1787440,1918512,2049584]
  | true, false, 8 => [149042,673330,1197618,1721906]
  | true, true, 8 => [149040,673328,1197616,1721904]
  | false, false, 9 => [46511,177583,292271,308655,423343,439727]
  | false, true, 9 => [46508,177580,292268,308652,423340,439724]
  | true, false, 9 => [259503,390575,521647]
  | true, true, 9 => [259500,390572,521644]
  | false, false, 10 => [51792,84560,117328,182864,215632,248400]
  | false, true, 10 => [51795,84563,117331,182867,215635,248403]
  | true, false, 10 => [2640,133712]
  | true, true, 10 => [2643,133715]
  | false, false, 11 => [15852,48620,81388,114156]
  | false, true, 11 => [15854,48622,81390,114158]
  | true, false, 11 => [3564,69100,101868]
  | true, true, 11 => [3566,69102,101870]
  | false, false, 12 => [8723,16915,25107]
  | false, true, 12 => [8721,16913,25105]
  | true, false, 12 => [2579,18963,27155]
  | true, true, 12 => [2577,18961,27153]
  | _, _, _ => []

def last : Bool → Nat → List Nat
  | false, 0 => [2577,8721,8723,10769,16913,16915,18961,25105,25107,27153]
  | true, 0 => [2579,10771,18963,27155]
  | false, 1 => [3485,5533,7069,7070,11677,13213,13214,13725,15261,15262,15773]
  | true, 1 => [3486,5534,11678,13726,15774]
  | false, 2 => [626,1137,1138,2674,3697,3698,4722,5233,5234,6770]
  | true, 2 => [625,2673,4721,6769]
  | false, 3 => [461,463,845,847,975,1487,1869,1871,1999]
  | true, 3 => [973,1485,1997]
  | false, 4 => [56,184,186,312,314,568,696,698,824,826]
  | true, 4 => [58,570]
  | false, 5 => [38,69,70,166,197,198,229,230]
  | true, 5 => [37,165]
  | false, 6 => [29,30,53,54,61,93,117,118,125]
  | true, 6 => [62,94,126]
  | false, 7 => [2,9,10,17,18]
  | true, 7 => [1]
  | false, 8 => [3,5,7,11,13,15]
  | true, 8 => [1,9]
  | false, 9 => [0,2]
  | true, 9 => [1,3]
  | _, _ => []

def Safe (table : Nat → List Nat) (width : Nat → Nat) (n : Nat) :=
  ∀ t : Fin n, 1≤width t.val ∧ width (t.val+1)≤width t.val-1 ∧
    ∀ p∈table t.val,
      (tick (p%2^(width t.val)))%2^(width (t.val+1))∈table (t.val+1) ∧
      (tick (2^(width t.val)+p%2^(width t.val)))%2^(width (t.val+1))∈table (t.val+1)

instance (table : Nat → List Nat) (width : Nat → Nat) (n : Nat) :
    Decidable (Safe table width n) := by unfold Safe;infer_instance

theorem checkFirst : ∀ d c, Safe (first d c) firstWidth 12 := by decide +kernel
theorem checkLast : ∀ e, Safe (last e) lastWidth 9 := by decide +kernel

theorem arrive {table : Nat → List Nat} {width : Nat → Nat} {n : Nat}
    {x : Row} {j : Int} {p : Nat} (ok : Safe table width n)
    (mem : p∈table 0) (w : Strip x j (width 0) p) :
    ∃ q∈table n, Strip (run x n) (j+↑n) (width n) q := by
  have z (t : Nat) (ht : t≤n) :
      ∃ q∈table t, Strip (frame x t) j (width t) q := by
    induction t with
    | zero => rw [Ruler.origin];exact ⟨_,mem,w⟩
    | succ t ih =>
      obtain ⟨q,hq,u⟩ := ih (by omega)
      obtain ⟨a,b,s⟩ := ok ⟨t,ht⟩
      dsimp only at a b s
      obtain ⟨l,r⟩ := s q hq
      exact u.branch.elim (fun v => ⟨_,l,v.next.trim (by omega) rfl⟩)
        (fun v => ⟨_,r,v.next.trim (by omega) rfl⟩)
  obtain ⟨q,hq,u⟩ := z n (by omega)
  refine ⟨_,hq,?_⟩
  intro i hi
  rw [show j+↑n+↑i=j+↑i+↑n by omega]
  exact u i hi

def set (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

def change (p i : Nat) (b : Bool) :=
  p ^^^ (((p.testBit i ^^ b).toNat) <<< i)

theorem change_bit (p j i : Nat) (b : Bool) :
    (change p j b).testBit i=if i=j then b else p.testBit i := by
  by_cases e : i=j
  · subst i
    simp only [change,Nat.testBit_xor,Nat.testBit_shiftLeft]
    cases g : p.testBit j <;> cases b <;> simp [g]
  rw [if_neg e,change,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases l : i<j
  · simp [show ¬j≤i by omega]
  simp [Nat.testBit_bool_to_nat,show i-j≠0 by omega]

theorem edit {x : Row} {j : Int} {k p : Nat} (w : Strip x j k p) (i : Nat) (b : Bool) :
    Strip (set x (j+↑i) b) j k (change p i b) := by
  intro r hr
  rw [set,change_bit,w r hr]
  by_cases e : r=i
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega)]

theorem output : ∀ e, ∀ p∈last e 9, p.testBit 0=e := by decide +kernel

theorem finish {x : Row} {e : Bool} {p : Nat}
    (mem : p∈last e 0) (w : Strip x (-13) (lastWidth 0) p) : run x 9 (-4)=e := by
  obtain ⟨q,hq,u⟩ := arrive (checkLast e) mem w
  have z := (u 0 (by decide)).trans (output e q hq)
  rwa [show (-13:Int)+↑(9:Nat)+↑(0:Nat)= -4 by decide] at z

def Link (x : Row) (d c : Bool) : Prop :=
  run x 12 (-2)=d ∧ run (run x 12) 9 (-4)=(d && !c) ∧ run (set (run x 12) (-2) true) 9 (-4)=(!c)

theorem joint : ∀ d c, ∀ p∈first d c 12,
    p.testBit 11=d ∧ p∈last (d && !c) 0 ∧ change p 11 true∈last (!c) 0 := by
  decide +kernel

theorem linkOut {y : Row} {d c : Bool} {q : Nat} (hq : q∈first d c 12)
    (u : Strip y (-13) 15 q) :
    y (-2)=d ∧ run y 9 (-4)=(d && !c) ∧ run (set y (-2) true) 9 (-4)=(!c) := by
  obtain ⟨i,l,r⟩ := joint d c q hq
  have f := (u 11 (by decide)).trans i
  have g := edit u 11 true
  rw [show (-13:Int)+↑(11:Nat)= -2 by decide] at f g
  exact ⟨f,finish l u,finish r g⟩

theorem pass {x : Row} {d c : Bool} {p : Nat}
    (mem : p∈first d c 0) (w : Strip x (-25) (firstWidth 0) p) : Link x d c := by
  obtain ⟨q,hq,u⟩ := arrive (checkFirst d c) mem w
  rw [show (-25:Int)+↑(12:Nat)= -13 by decide] at u
  exact linkOut hq u

def raw (a b c : Bool) (z : Fin 8) :=
  ((z.val ||| a.toNat) <<< 32) + (Phase.header a <<< 28) +
  (clock b 9 <<< 2) + (clock c 9 >>> 24)

def select (a b s : Bool) := !a && b && s

theorem enter : ∀ a b c s, ∀ z : Fin 8,
    change (tick (tick (raw a b c z))%2^31) 26 s∈first (select a b s) c 0 := by
  decide +kernel

theorem pulse {x : Row} {a b c : Bool} {z : Fin 8}
    (w : Strip x (-27) 35 (raw a b c z)) (s : Bool) :
    Link (Phase.replace (run x 2) s) (select a b s) c := by
  have u : Strip (frame x 0) (-27) 35 (raw a b c z) := by rw [Ruler.origin];exact w
  have v : Strip (run x 2) (-25) 31 (tick (tick (raw a b c z))) := by
    intro i hi
    rw [show -25+↑i= -27+↑i+↑(2:Nat) by omega]
    exact u.next.next i hi
  have f := v.trim (m:=31) (q:=tick (tick (raw a b c z))%2^31) (by omega) rfl
  exact pass (enter a b c s z) (edit f 26 s)

end Rule30.HiddenTile.Cascade
