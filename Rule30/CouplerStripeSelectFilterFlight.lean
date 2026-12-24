import Rule30.CouplerStripeSelectFilterFrame

/-! A passive inverse carries the last instruction to a fixed 16-cell converter, allowing any one of four launch phases. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def coast (d : Nat) := 56+d
def entry (d : Nat) : Int := 129+2*↑d
def panel (d : Nat) : Row := Gate.literal 1 (word d)
def tray (d : Nat) := Code.rewind (panel d) 17 (coast d)

theorem wide (d : Nat) : Shared 17 (panel d) blanks :=
  Gate.blank 1 (width d)

theorem resume (d : Nat) : right (tray d) (coast d)=panel d :=
  Code.restore (wide d) _

variable {x : Row} {d : Nat} {a b : Bool}

theorem empty (h : Inlet x (tray d) (entry d) a b)
    (t : Nat) (j : Int) (l : 17≤j) (e : j+2*↑t<entry d) :
    right x t j=false := by
  rw [Code.cone h.lower _ _ (by omega) e,tray,(Code.still (wide d) (coast d)).after _ j l,fixed]
  rfl

theorem arrive (h : Inlet x (tray d) (entry d) a b)
    (t : Nat) (l : t≤coast d) :
    Match (right x t) (entry d-2*↑t) (Trail.fly (Trail.bits x (entry d)) t) 10 := by
  induction t with
  | zero => rw [Switch.Register.start,Trail.fly];simpa using Trail.packedAt x (entry d)
  | succ t ih =>
    rw [Trail.fly,show entry d-2*↑(t+1:Nat)=entry d-2*↑t-2 by omega]
    apply Trail.front (ih (by omega))
    · exact empty h t _ (by unfold entry; unfold coast at l; omega) (by omega)
    exact empty h t _ (by unfold entry; unfold coast at l; omega) (by omega)

theorem packet (h : Inlet x (tray d) (entry d) a b) :
    ∃z, Match (right x (coast d)) 1 (front d a b z) 26 := by
  let w : Fin 1024 := ⟨Trail.bits x (entry d), Plan.Packed.pack_lt _ _⟩
  have v : Latch.valid w.val a b := h.carry.known
  have g := Latch.settle w v.1 11
  rw [v.2.1,v.2.2] at g
  obtain ⟨z,u⟩ : ∃z, Trail.fly (Trail.bits x (entry d)) 56=Latch.code a b z := by
    rcases g with m|m
    · exact ⟨false,m⟩
    exact ⟨true,m⟩
  have f := arrive h (coast d) (Nat.le_refl _)
  rw [show entry d-2*↑(coast d)=17 by unfold entry coast;omega,coast,Trail.flyAdd,u] at f
  refine ⟨z,?_⟩
  intro i k
  rw [front,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases l : i<16
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,
      Code.cone h.lower _ _ (by omega) (by unfold coast entry;omega),resume]
    exact Gate.cells 1 _ 16 i l
  have e : (word d).testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width d)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [e,Bool.false_or,decide_eq_true (by omega),Bool.true_and,
    show (1:Int)+↑i=17+↑(i-16:Nat) by omega]
  exact f _ (by omega)

end Rule30.WriteChain.Select.Filter
