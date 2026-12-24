import Rule30.CouplerStripeSelectFilterPatch

/-! Each instruction has its own two physical operands on the running orbit. Outside three input sites the entire initial row is independent of the initial data pair. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap span installed)
open Rule30.WriteChain.Bank

theorem programCell (xs : List Op) (n : Nat) (w : Nat → Bool) (s : State) (j : Int)
    (l : 0<j+offset xs n) :
    patch xs n w s j=feed xs (trim xs n) s (j+offset xs n) := by
  have h := read xs n w s 0 (j+offset xs n) l
  rwa [Switch.Register.start,Switch.Register.start,Int.add_sub_cancel] at h

theorem inputs (xs : List Op) (n : Nat) (w : Nat → Bool) (s : State) :
    let x := patch xs n w s
    let j := pin xs n
    x j=s.1 ∧ x (j+1)=true ∧ x (j+2)=s.2 ∧ x (j+3)=s.2 := by
  have g : 0<Latch.pos (entry (trim xs n)) xs := by unfold Latch.pos entry;omega
  dsimp only [pin]
  refine ⟨?_,?_,?_,?_⟩ <;> rw [programCell _ _ _ _ _ (by omega),feed,Latch.seed,Latch.input] <;>
    split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> try omega
  all_goals first | rfl | split <;> try omega
  all_goals first | rfl | split <;> try omega

  all_goals rfl

theorem shared (xs : List Op) (n : Nat) (w : Nat → Bool) (s v : State) (j : Int)
    (l : j≠pin xs n) (m : j≠pin xs n+2) (r : j≠pin xs n+3) :
    patch xs n w s j=patch xs n w v j := by
  by_cases z : j≤ -offset xs n
  · exact constant _ _ _ _ _ _ _ z
  unfold pin at *
  rw [programCell _ _ _ _ _ (by omega),programCell _ _ _ _ _ (by omega)]
  simp only [feed,Latch.seed,Latch.input,if_neg (by omega :
    j+offset xs n≠Latch.pos (entry (trim xs n)) xs),
    if_neg (by omega : ¬(j+offset xs n=Latch.pos (entry (trim xs n)) xs+2 ∨
      j+offset xs n=Latch.pos (entry (trim xs n)) xs+3))]

theorem one (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (j : Int)
    (l : j≠pin xs n) : patch xs n w (false,b) j=patch xs n w (true,b) j := by
  by_cases z : j≤ -offset xs n
  · exact constant _ _ _ _ _ _ _ z
  unfold pin at l
  rw [programCell _ _ _ _ _ (by omega),programCell _ _ _ _ _ (by omega)]
  have g := Latch.only (tray (trim xs n)) (entry (trim xs n)) xs b (j+offset xs n)
    (by unfold entry;omega)
  rw [decide_eq_false (by omega)] at g
  exact (show ∀a c : Bool,(a ^^ c)=false → a=c by decide) _ _ g

end Rule30.WriteChain.Select.Filter
