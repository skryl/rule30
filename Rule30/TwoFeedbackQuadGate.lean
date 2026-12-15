import Rule30.TwoFeedbackPad

/-!
A four-state live low register. A positive high track permits low
values 0 and 2. When that track runs out all four levels circulate.
The Y-zero flag enters the high bit of the next live register. The
comparison run changes just that raw flag in the six possible cases.
-/
namespace Rule30.Two.Feedback.Quad
open Packet Plan.Packed Routing Routing.Op Stride Recurrent Recurrent.Line

abbrev Level := Fin 4
abbrev Case := Fin 6

def phase (l : Level) : Phase := [6,4,2,0][l.val]!
def low (l : Level) := decide (l.val%2=1)
def high (l : Level) := decide (2≤l.val)
def flipped (l : Level) := l+2

def empty (c : Case) := decide (2≤c.val)
def level (c : Case) : Level := [0,2,0,1,2,3][c.val]!
def flag (c : Case) := decide (c.val=2)
def residual (c : Case) := decide (c.val=1 ∨ c.val=5)
def written (c : Case) (e : Bool) : Level :=
  let b := if empty c then level c+3 else level c
  if e then flipped b else b

def cmd (z : Bool) : Op := ⟨13,19,if z then 280326 else 107309,if z then 12 else 10⟩

theorem cmd_safe (z : Bool) : (cmd z).Safe := by
  cases z
  · constructor <;> decide +kernel
  exact safe

def slot (z : Bool) (y : Row) := (cmd z).load (Line.clock 41 y)

def Initial (x y : Row) (c : Case) := At x (slot (empty c) y) (phase (level c))

def branch (x : Row) (e : Bool) :=
  if e then toggle (run x 201) (-20) else run x 201

def resume (x : Row) : Row := fun i => run x 345 (i-252)

theorem ordinary (x : Row) : resume (branch x false)=frame x 42 := by
  funext i
  rw [resume,branch,if_neg (by decide),← run_add]
  rfl

theorem single (x : Row) (i : Int) : branch x true i≠branch x false i ↔ i= -20 :=
  toggle_one _ _ _

private def beginWord (c : Case) :=
  join 1 19 (cmd (empty c)).bits (word (phase (level c)))
private def one (c : Case) := evolve (beginWord c) 13
private def wide (c : Case) := join 1 779 (prior 41) (one c)
private def mid (c : Case) := evolve (wide c) 188
private def altered (c : Case) (e : Bool) :=
  if e then mid c ^^^ (1 <<< 577) else mid c
private def size (c : Case) := [105, 103, 105, 102, 103, 104][c.val]!
private def width (c : Case) := [608, 627, 616, 613, 618, 620][c.val]!
private def middleSteps (c : Case) := Stride.parse [
    "113333333333333313333333333333333333333333333333333333311333333333",
    "333333313133333333333333333333333333311333333331333333333333333333",
    "11333333333333331313333333313133333333333333333333133133333333333333",
    "33331333333333333333333313133333333131333333333333333333331331333313",
    "33333331313333333333333333333313313333133133333333333333333333333311",
    "33333313133333333131333333333333333333331331333313313333333333333333"][c.val]!
private def finishSteps (c : Case) (e : Bool) := Stride.parse [
    "33333333333333333333313333333333333333333333133333333133133333333333333333333333333333333331333333333333333333333333331",
    "33333333333333333333333333333333333333333133333333333333333333333333333333333333333331331333333331133333333331333333333",
    "1333333333313333333331331333333333333333333333333313311333333333333333333333333333331133333333333333333333333333333333333",
    "13333333333133333333333333333333133333333333333333333333333333333311333333333333333333333333133333333333333333333333333",
    "1133333333333333331333333333313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333331",
    "3333333333131333333333333313133333333333133333333333333333333333333333333313333313333333333133333313333333333333333333333",
    "31333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333333333333333333331",
    "1133333333333333313333333333333333333333333333133333333333333333331333331333333331333333333333133333333333133333333333333",
    "1133333333313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333331333333333313",
    "33333333333333333333333333113333333333333333333333333333333333333333333333333333311333333333333333331333333333333333331",
    "33333333133333333331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333",
    "3333333311333333331333313333331313333333331333333333333313333333333333313333333333333333333333333333333333333333333333333"][2*c.val+e.toNat]!

private theorem first_ok (c : Case) :
    checkSteps (one c) (size c) 121 (beginWord c) (Stride.parse "13333")=true := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem mid_ok (c : Case) :
    elapsed (middleSteps c)=188 ∧
    checkSteps (mid c) (width c) (779+size c) (wide c) (middleSteps c)=true ∧
    584<width c ∧ (mid c).testBit 577=flag c ∧ (mid c).testBit 584=residual c ∧
    (mid c).testBit 574=low (written c false) := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 9000000 in
private theorem finish_ok (c : Case) (e : Bool) :
    elapsed (finishSteps c e)=345 ∧
    checkSteps (word (phase (written c e))) 102 (width c)
      (altered c e) (finishSteps c e)=true := by
  decide +revert +kernel

private theorem write_bits (c : Case) (e : Bool) : high (written c e)=(residual c ^^ (flag c ^^ e)) ∧
      low (written c e)=low (written c false) := by
    decide +revert +kernel

variable {x y : Row} {c : Case} (r : Initial x y c)
include r

private theorem begin_data : Has x (-19) 121 (beginWord c) :=
  ((readied (cmd_safe (empty c)) r.base).1).append r.data

private theorem first_left :
    LeftEq (frame x 1) (Line.clock 41 y) := by
  intro i a
  have e := (readied (cmd_safe (empty c)) r.base).2 i a
  change run x 13 (i+13-19)=_ at e
  rw [show i+13-19=i-6 by omega] at e
  exact e

private theorem prepared_mid : Has (run x 201) (-597) (width c) (mid c) := by
  have a := sound (begin_data r) (first_ok c)
  rw [show elapsed (Stride.parse "13333")=13 by decide] at a
  have d : Has (frame x 1) 0 (size c) (one c) := by
    intro i l
    rw [a i l,frame]
    congr 1
    omega
  have pre : Has (frame x 1) (-779) 779 (prior 41) := by
    have f := Recurrent.before (x:=ground) (fun _ _ => rfl) 41 (by decide)
    intro i l
    rw [first_left r _ (by omega),command_word 41 y _ (by omega) (by omega)]
    exact f i l
  have u := sound (pre.append d) (mid_ok c).2.1
  rw [(mid_ok c).1] at u
  intro i l
  rw [u i l]
  unfold frame
  rw [translate,← run_add]
  congr 1
  omega

theorem taps :
    run x 201 (-20)=flag c ∧ run x 201 (-13)=residual c ∧
    run x 201 (-23)=low (written c false) := by
  have u := prepared_mid r
  obtain ⟨_,_,n,a,b,d⟩ := mid_ok c
  exact ⟨(u 577 (by omega)).symm.trans a,(u 584 n).symm.trans b,
    (u 574 (by omega)).symm.trans d⟩

private theorem protected_left (e : Bool) :
    LeftEq (resume (branch x e)) y := by
  let v : Row := fun i => run (branch x e) 7 (i-96)
  have a : LeftEq v (frame x 16) := by
    intro i l
    change run (branch x e) 7 (i-96)=run x 208 (i-96)
    rw [show 208=201+7 by decide,run_add]
    apply light_cone
    intro j _ hi
    cases e
    · rfl
    exact if_neg (show j≠ -20 by omega)
  have f := first_left r
  rw [show 41=15+26 by decide,clock_add] at f
  have u := clock_read f
  rw [← frame_add] at u
  have v26 := clock_read (a.trans u)
  have same : frame v 26=resume (branch x e) := by
    funext i
    unfold frame v resume
    rw [translate,← run_add]
    congr 1
    omega
  rwa [same] at v26

theorem return_control (e : Bool) :
    At (resume (branch x e)) y (phase (written c e)) := by
  have m : Has (branch x e) (-597) (width c) (altered c e) := by
    cases e
    · rw [branch,altered,if_neg (by decide),if_neg (by decide)]
      exact prepared_mid r
    rw [branch,altered,if_pos rfl,if_pos rfl]
    have e := changed (prepared_mid r) 577
    rw [show (-597:Int)+↑(577:Nat)= -20 by decide] at e
    exact e
  have v := sound m (finish_ok c e).2
  rw [(finish_ok c e).1] at v
  refine ⟨protected_left r e,?_⟩
  intro i l
  rw [v i l,resume]
  congr 1
  omega

theorem wires (e : Bool) :
    high (written c e)=(branch x e (-13) ^^ branch x e (-20)) ∧
    low (written c e)=branch x e (-23) := by
  obtain ⟨u,v,w⟩ := taps r
  have f := write_bits c e
  cases e <;> simpa [branch,toggle,u,v,w] using f

end Rule30.Two.Feedback.Quad
