import Rule30.RecurrentProgram
import Rule30.TwoMachine

/-!
The Y register is a unary amount h plus a live bit b. On an
X-positive command z says h=0. At tick 98 site 25 is the full Y
zero test and site 33 the residual low bit after DECJZ. A change
of just site 25 reverses the next stored low bit in all four cases.
The returning packet has the same layout after either decision.
-/
namespace Rule30.Two.Feedback
open Packet Plan.Packed Routing.Op Stride Recurrent Recurrent.Line

def code (z : Bool) : Instruction := (z,!z)
def packet (b : Bool) := signal (!b)
def zero (z b : Bool) := z && !b
def residual (z b : Bool) := !z && b
def written (z b e : Bool) := residual z b ^^ (zero z b ^^ e)

/-- e=false is ordinary Rule 30. The comparison starts by changing
the computed zero flag at tick 98 and leaves all other cells intact. -/
def branch (x : Row) (e : Bool) :=
  if e then toggle (run x 98) 25 else run x 98

def resume (x : Row) : Row := fun i => run x 422 (i-240)

theorem ordinary (x : Row) : resume (branch x false)=frame x 40 := by
  funext i
  rw [resume,branch,if_neg (by decide),← run_add]
  rfl

theorem single (x : Row) (i : Int) : branch x true i≠branch x false i ↔ i=25 :=
  toggle_one _ _ _

private def beginWord (z b : Bool) :=
  join 1 19 (opcode (code z)) (word (packet b))

private def one (z b : Bool) := evolve (beginWord z b) 13
private def size (b : Bool) := 105-2*b.toNat
private def wide (z b : Bool) := join 1 741 (prior 39) (one z b)
private def mid (z b : Bool) := evolve (wide z b) 85
private def altered (z b e : Bool) :=
  if e then mid z b ^^^ (1 <<< 687) else mid z b

private def width (z b : Bool) := [722,726,720,724][2*z.toNat+b.toNat]!
private def middleSteps (z b : Bool) := Stride.parse [
    "1133333333333333131333333333333",
    "33333331333333333333333333333",
    "1133333333333333133333333331333",
    "3333333131333333333333333331133"][2*z.toNat+b.toNat]!
private def finishSteps (z b e : Bool) := Stride.parse [
    "1133333333333333333133133331331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333333333333333333331",
    "133333333133333133333333333333333333333333333133333333133333133331333311333313313333333333333333133333333333333333333333333333133333333333333133333333",
    "33333331331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333",
    "33333333313313333333333133133333333333333333333333333133333331333333333333333333333333333333333333333333333331333333333333333333133333333333333333",
    "31133333333333333333133333333333133333333333333333331333333333333333313333333331333333333333333133333313333333333333313333113333333333333313133331331331",
    "311333333333333133333333333333333133113333333313133333333333333333333333133333333311333333333333333333333333133333333333313331333333333333333333333333",
    "33333333333333333333333331133333333333333313333333333331333333333333333333333333333333333333333333333333333113333333313331333333333333333333333333",
    "3313333333133313333333333333333333333133333333333333333313333333331333333333311333313331333333333133333313333333333333313333113333333333333313133331331331"][4*z.toNat+2*b.toNat+e.toNat]!

private theorem first_ok (z b : Bool) :
    checkSteps (one z b) (size b) 121 (beginWord z b) (Stride.parse "13333")=true ∧
    (evolve (beginWord z b) 1).testBit 0=(!z) ∧
    (evolve (beginWord z b) 1).testBit 92=b := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem mid_ok (z b : Bool) :
    elapsed (middleSteps z b)=85 ∧
    checkSteps (mid z b) (width z b) (741+size b) (wide z b) (middleSteps z b)=true ∧
    695<width z b ∧
    (mid z b).testBit 687=zero z b ∧
    (mid z b).testBit 695=residual z b ∧
    (mid z b).testBit 691=b ∧ (mid z b).testBit 665=(!z) := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 9000000 in
private theorem finish_ok (z b e : Bool) :
    elapsed (finishSteps z b e)=422 ∧
    checkSteps (word (packet (written z b e))) 102 (width z b)
      (altered z b e) (finishSteps z b e)=true := by
  decide +revert +kernel

variable {x y : Row} {z b : Bool} (r : Setup x y (code z) (!b))
include r

private theorem begin_data : Has x (-19) 121 (beginWord z b) :=
  r.command.append r.data

theorem at_one : run x 1 (-18)=(!z) ∧ run x 1 74=b := by
  have h := (begin_data r).after (m:=119) 1 (by decide)
  exact ⟨(h 0 (by decide)).symm.trans (first_ok z b).2.1,
    (h 92 (by decide)).symm.trans (first_ok z b).2.2⟩

private theorem first_left :
    LeftEq (frame x 1) (Line.clock 39 y) := by
  intro i a
  have e := (readied (op_safe (code z)) r.base).2 i a
  change run x 13 (i+13-19)=_ at e
  rw [show i+13-19=i-6 by omega] at e
  exact e

private theorem prepared_mid : Has (run x 98) (-662) (width z b) (mid z b) := by
  have a := sound (begin_data r) (first_ok z b).1
  rw [show elapsed (Stride.parse "13333")=13 by decide] at a
  have d : Has (frame x 1) 0 (size b) (one z b) := by
    intro i l
    rw [a i l,frame]
    congr 1
    omega
  have pre : Has (frame x 1) (-741) 741 (prior 39) := by
    have f := Recurrent.before (x:=ground) (fun _ _ => rfl) 39 (by decide)
    intro i l
    rw [first_left r _ (by omega),command_word 39 y _ (by omega) (by omega)]
    exact f i l
  have u := sound (pre.append d) (mid_ok z b).2.1
  rw [(mid_ok z b).1] at u
  intro i l
  rw [u i l]
  unfold frame
  rw [translate,← run_add]
  congr 1
  omega

theorem taps :
    run x 98 25=zero z b ∧ run x 98 33=residual z b ∧
    run x 98 29=b ∧ run x 98 3=(!z) := by
  have u := prepared_mid r
  obtain ⟨_,_,n,a,c,d,f⟩ := mid_ok z b
  exact ⟨(u 687 (by omega)).symm.trans a,(u 695 n).symm.trans c,
    (u 691 (by omega)).symm.trans d,(u 665 (by omega)).symm.trans f⟩

private theorem protected_left (e : Bool) :
    LeftEq (resume (branch x e)) y := by
  let v : Row := fun i => run (branch x e) 6 (i-48)
  have a : LeftEq v (frame x 8) := by
    intro i l
    change run (branch x e) 6 (i-48)=run x 104 (i-48)
    rw [show 104=98+6 by decide,run_add]
    apply light_cone
    intro j _ hi
    cases e
    · rfl
    exact if_neg (show j≠25 by omega)
  have f := first_left r
  rw [show 39=7+32 by decide,clock_add] at f
  have u := clock_read f
  rw [← frame_add] at u
  have v32 := clock_read (a.trans u)
  have same : frame v 32=resume (branch x e) := by
    funext i
    unfold frame v resume
    rw [translate,← run_add]
    congr 1
    omega
  rwa [same] at v32

theorem return_control (e : Bool) :
    At (resume (branch x e)) y (packet (written z b e)) := by
  have m : Has (branch x e) (-662) (width z b) (altered z b e) := by
    cases e
    · rw [branch,altered,if_neg (by decide),if_neg (by decide)]
      exact prepared_mid r
    rw [branch,altered,if_pos rfl,if_pos rfl]
    have e := changed (prepared_mid r) 687
    rw [show (-662:Int)+↑(687:Nat)=25 by decide] at e
    exact e
  have v := sound m (finish_ok z b e).2
  rw [(finish_ok z b e).1] at v
  refine ⟨protected_left r e,?_⟩
  intro i l
  rw [v i l,resume]
  congr 1
  omega

theorem wires (e : Bool) :
    branch x e 25=(zero z b ^^ e) ∧ branch x e 33=residual z b := by
  obtain ⟨u,v,_⟩ := taps r
  cases e <;> simp [branch,toggle,u,v]

end Rule30.Two.Feedback
