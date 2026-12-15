import Rule30.DoubleTapeProbeMount
import Rule30.DoubleTapeTritGuard

/-! One fixed detector serves every geometric delay and both
arbitrary register widths. No earlier hit is possible, even while
the shifted detector lies in unconstrained material. A single
east marker switch selects whether the joint borrow can fire. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler
set_option Elab.async false

def stop := Trit.script (fun _ => id) (some 0)
def wire (m : Nat) (r : Registers) := Station.Port.depth (elapsed m r)
def program (m : Nat) (r : Registers) :=
  make (r.make (Trit.arm (wire m r) false 0 stop))
def focus (m : Nat) (r : Registers) (x : Row) :=
  shift (station x m) (-2-↑(8*wire m r:Nat))
def date (m : Nat) (r : Registers) := elapsed m r+Trit.delay (wire m r)
def unit (m : Nat) (r : Registers) (p : Bool) (n : Nat) :=
  focus m r (board p m n (program m r))
def control (m : Nat) (r : Registers) (p b : Bool) :=
  focus m r (switch p m (program m r) b)
def site (m : Nat) (r : Registers) : Int := 16-6464*(m:Int)+8*wire m r

variable {x : Row} {m n : Nat} {p q : Bool} {r : Registers}

theorem Mounted.ready (h : Mounted x p m n (program m r)) (le : m≤n) :
    Trit.Ready (focus m r x) (elapsed m r) (wire m r) false 0
      (!(r.gate (p ^^ decide (m=n)))) stop := by
  obtain ⟨_,_,l,g⟩ := h.arithmetic (r:=r) (y:=Trit.arm (wire m r) false 0 stop) le
  let z := run (station x m) (elapsed m r)
  let v := r.gate (p ^^ decide (m=n))
  have bits (w : Row) (q : Bool) (a : Mode w (closed q)) :
      w (-2)=(!q) ∧ w (-1)=true := by
    refine ⟨(a.now 0 (by unfold width;omega)).trans ?_,
      (a.now 1 (by unfold width;omega)).trans ?_⟩ <;> cases q <;> decide
  obtain ⟨a,b⟩ := bits z v g
  refine ⟨shift z (-2),l,a,b,?_,Or.inr (by unfold wire Station.Port.depth;omega)⟩
  funext j
  have e := congrFun (move (station x m) (-2-↑(8*wire m r:Nat)) (elapsed m r)) (j-elapsed m r)
  rw [frame,Int.sub_add_cancel,shift,frame,show
    j-↑(elapsed m r)+(-2-↑(8*wire m r:Nat))+↑(elapsed m r)=j+ -↑(8*wire m r:Nat)+ -2
      by omega] at e
  exact e

private theorem endpoint (q : Bool) :
    Trit.apply false 0 (!q)=0 ↔ q=true := by cases q <;> decide

theorem Mounted.alarm (h : Mounted x p m n (program m r)) (le : m≤n) (t : Nat) :
    (bell 0).fires (run (focus m r x) t) ↔
    t=date m r ∧ (p ^^ decide (m=n))=true ∧ r.a.value=0 ∧ r.b.value=0 := by
  have a := h.ready le
  rw [a.clock (P:=fun _ => id) (h:=some 0) (by unfold wire Station.Port.depth;omega)]
  constructor
  · rintro ⟨i,valid,e,s⟩
    have z := valid 0 rfl
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero] at e
    rw [show i=0 by omega] at s
    exact ⟨e,(Registers.gate.true_iff ..).mp ((endpoint _).mp s)⟩
  rintro ⟨e,v⟩
  refine ⟨0,fun _ _ => Nat.zero_le _,?_,(endpoint _).mpr ((Registers.gate.true_iff ..).mpr v)⟩
  rwa [Nat.mul_zero,Nat.add_zero]

theorem unit.exact (p : Bool) (le : m≤n) (r : Registers) (t : Nat) :
    (bell 0).fires (run (unit m r p n) t) ↔
    t=date m r ∧ (p ^^ decide (m=n))=true ∧ r.a.value=0 ∧ r.b.value=0 :=
  (board.ready p m n (program m r)).alarm le t

theorem control.single (m : Nat) (r : Registers) (p : Bool) (j : Int) :
    control m r p false j≠control m r p true j ↔ j=site m r := by
  simp only [control,focus,station,shift,switch.single]
  unfold site index duration
  omega

theorem control.exact (m : Nat) (r : Registers) (p b : Bool) (t : Nat) :
    (bell 0).fires (run (control m r p b) t) ↔
    t=date m r ∧ (p ^^ b)=true ∧ r.a.value=0 ∧ r.b.value=0 := by
  have a := switch.ready p m (program m r) b
  have l : m≤amount m b := by cases b <;> simp [amount]
  have eq : decide (m=amount m b)=b := by cases b <;> simp [amount]
  rw [control,a.alarm l,eq]

theorem control.eventually (m : Nat) (r : Registers) (p b : Bool) :
    (bell 0).eventually (control m r p b) ↔
      (p ^^ b)=true ∧ r.a.value=0 ∧ r.b.value=0 := by
  constructor
  · rintro ⟨t,h⟩
    exact ((control.exact m r p b t).mp h).2
  intro h
  exact ⟨date m r,(control.exact m r p b _).mpr ⟨rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
