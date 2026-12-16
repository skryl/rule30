import Rule30.QueueVetoXnorLayer

/-! One surviving emitted word. A high at either selected residue
supplies the same next word, at a new index. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

def four (n : Nat) := 4*n-23
def eight (n : Nat) := 8*n-46
def Live (w : Word) := ∀ i,2≤((Latch.machine P).state (false,w) i).2.length

theorem retain {w v : Word} {d : Nat} (l : 2^d<w.length)
    (s : (Latch.machine P).state (false,w) d=(false,v)) (h : Live v) : Live w := by
  intro i
  by_cases e : i<d
  · have z := Latch.wide P (false,w) i
    have y := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt e)
    apply Nat.le_of_not_gt
    intro u
    have p := Nat.mul_le_mul_left (2^i) (show ((Latch.machine P).state (false,w) i).2.length≤1
      by omega)
    change w.length≤_ at z
    rw [Nat.mul_one] at p
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [Machine.advance,s]
  exact h _

variable {n k j : Nat}

theorem fourth (l : j+8≤n) (r : k=4*j ∨ k+3=4*j) :
    (Latch.machine P).state (false,layer (four n) k) 2=(false,layer n j) := by
  have e : k+6≤four n := by unfold four;omega
  have p : pick 4 2 (layer (four n) k)=one (n-6) j := by
    apply List.ext_getElem?
    intro i
    rw [pick_at_of_pos (by decide),atLayer e,one_at (by omega)]
    simp only [show (4*i+2<four n) ↔ i<n-6 by unfold four;omega]
    by_cases a : i=j
    · rw [decide_eq_true (by omega),decide_eq_true a]
    rw [decide_eq_false (by omega),decide_eq_false a]
  rw [Latch.selected P _ 0 (by rw [size e,four];change _%4=1;omega),Select]
  change (false,[false] ++ (pick 4 2 _).flatMap _) = _
  rw [p,emitted (by omega),Nat.sub_add_cancel (by omega)]

theorem eighth (l : j+8≤n) (r : k+1=8*j ∨ k=8*j+2) :
    (Latch.machine P).state (false,layer (eight n) k) 3=(false,layer n j) := by
  have e : k+6≤eight n := by unfold eight;omega
  have p : pick 8 4 (layer (eight n) k)=one (n-6) j := by
    apply List.ext_getElem?
    intro i
    rw [pick_at_of_pos (by decide),atLayer e,one_at (by omega)]
    simp only [show (8*i+4<eight n) ↔ i<n-6 by unfold eight;omega]
    by_cases a : i=j
    · rw [decide_eq_true (by omega),decide_eq_true a]
    rw [decide_eq_false (by omega),decide_eq_false a]
  rw [Latch.selected P _ 1 (by rw [size e,eight];change _%8=2;omega),Select]
  change (false,[false] ++ (pick 8 4 _).flatMap _) = _
  rw [p,emitted (by omega),Nat.sub_add_cancel (by omega)]

theorem fourLive (l : j+8≤n) (r : k=4*j ∨ k+3=4*j) (h : Live (layer n j)) :
    Live (layer (four n) k) := by
  apply retain _ (fourth l r) h
  rw [size (by unfold four;omega)]
  change 4<four n
  unfold four;omega

theorem eightLive (l : j+8≤n) (r : k+1=8*j ∨ k=8*j+2) (h : Live (layer n j)) :
    Live (layer (eight n) k) := by
  apply retain _ (eighth l r) h
  rw [size (by unfold eight;omega)]
  change 8<eight n
  unfold eight;omega

end Rule30.QueueVeto.Xnor
