import Rule30.TrackNativeResult

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def input (u : Word) : Row := fun i =>
  decide (-(body u:Int)≤i ∧ i≤0 ∧ i%2=0)

def edge (u : Word) := -(body u:Int)
def origin (u : Word) (t : Nat) := edge u+↑t

theorem even (u : Word) : edge u%2=0 := by
  have := Queue.twice u
  unfold edge;omega

theorem blank (u : Word) (i : Int) (l : i<edge u ∨ 0<i) : input u i=false := by
  unfold input;unfold edge at l;exact decide_eq_false (by omega)

theorem low (u : Word) : input u (edge u+1)=false := by
  unfold input;have := even u;exact decide_eq_false (by omega)

theorem beginAt (u : Word) : input u (edge u)=true := by
  have := even u;unfold edge at *;exact decide_eq_true (by omega)

theorem left (u : Word) (t : Nat) :
    run (input u) t (edge u-↑t)=true ∧
    ∀i,i<edge u-↑t → run (input u) t i=false := by
  induction t with
  | zero =>
    simp only [run,Int.natCast_zero,Int.sub_zero]
    exact ⟨beginAt u,fun i l => blank u _ (.inl l)⟩
  | succ t ih =>
    rw [run]
    constructor
    · rw [step,ih.2 _ (by omega),ih.2 _ (by omega),
        show edge u-↑(t+1:Nat)+1=edge u-↑t by omega,ih.1];rfl
    intro i h
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

theorem right (u : Word) (t : Nat) :
    run (input u) t t=true ∧
    ∀i,(t:Int)<i → run (input u) t i=false := by
  induction t with
  | zero =>
    simp only [run,Int.natCast_zero]
    exact ⟨decide_eq_true (by omega),fun i l => blank u _ (.inr l)⟩
  | succ t ih =>
    rw [run]
    constructor
    · rw [step,ih.2 (↑(t+1:Nat)) (by omega),ih.2 (↑(t+1:Nat)+1) (by omega),
        show (↑(t+1:Nat):Int)-1=t by omega,ih.1];rfl
    intro i h
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

end Rule30.TrackStripe
