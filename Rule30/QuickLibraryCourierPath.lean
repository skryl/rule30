import Rule30.QuickLibraryCourier

/-!
Propagate the selected bit through an arbitrarily long interval. Data
on lower rays can replace the background right up to the destination.
Two trajectories launched with opposite selected bits leave the data
there identical while the signal is on its way.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

def turn (q : Bool) : Nat → Bool
  | 0 => q
  | k+1 => !turn q k

def carry (q b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => send (turn q k) (carry q b k)

def edge (j : Int) (k : Nat) := j-13*↑k

theorem edge_next (j : Int) (k : Nat) : edge j (k+1)=edge j k-13 := by
  unfold edge; omega

theorem two (q b : Bool) (k : Nat) :
    turn q (k+2)=turn q k ∧ carry q b (k+2)=(!carry q b k) := by
  simp only [turn,carry,send]
  cases turn q k <;> cases carry q b k <;> decide

theorem four (q b : Bool) (k : Nat) :
    turn q (4*k)=q ∧ carry q b (4*k)=b := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k h =>
    rw [show 4*(k+1)=4*k+2+2 by omega,(two q b _).1,(two q b _).2,
      (two q b _).1,(two q b _).2,Bool.not_not]
    exact h

theorem opposite (q b : Bool) (k : Nat) : carry q (!b) k=(!carry q b k) := by
  induction k with
  | zero => rfl
  | succ k h => rw [carry,carry,h,send,send]; cases carry q b k <;> cases turn q k <;> rfl

variable {x y : Row} {r j : Int} {t : Nat} {q b : Bool}

theorem Ready.go (h : Ready x t j q b) (k : Nat) :
    Ready (moving x (8*k)) (t+8*k) (edge j k) (turn q k) (carry q b k) := by
  induction k with
  | zero => simpa [turn,carry,edge]
  | succ k ih =>
    rw [Nat.mul_succ,moving_add,←Nat.add_assoc,edge_next,turn,carry]
    exact ih.next

/-- The region below and including the receiver is arbitrary. -/
def Drive (x : Row) (r : Int) (t : Nat) (j : Int) (q b : Bool) :=
  ∃ z, Ready z t j q b ∧ Upper r x z

theorem Ready.drive (h : Ready x t j q b) (r : Int) : Drive x r t j q b :=
  ⟨x,h,fun _ _ => rfl⟩

theorem Drive.copy (h : Drive x r t j q b) (a : Upper r y x) : Drive y r t j q b := by
  obtain ⟨z,h,e⟩ := h
  exact ⟨z,h,fun i hi => (a i hi).trans (e i hi)⟩

theorem Drive.go (h : Drive x r t j q b) (k : Nat) :
    Drive (moving x (8*k)) r (t+8*k) (edge j k) (turn q k) (carry q b k) := by
  obtain ⟨z,h,e⟩ := h
  exact ⟨_,h.go k,above e _⟩

theorem Drive.next (h : Drive x r t j q b) :
    Drive (moving x 8) r (t+8) (j-13) (!q) (send q b) := by
  obtain ⟨z,h,e⟩ := h
  exact ⟨_,h.next,above e _⟩

theorem slot_gt (q : Bool) (j : Int) : j+13<slot j q := by
  cases q <;> simp only [slot,offset] <;> split <;> omega

theorem Drive.raw (h : Drive x r t j q b) (le : r≤j) : x (slot j q)=b := by
  obtain ⟨z,h,e⟩ := h
  rw [e _ (by have := slot_gt q j; omega),h.read]

theorem Drive.pair (h : Drive x r t j q b) (le : r≤j) : x (j+2)=q ∧ x (j+3)=q := by
  obtain ⟨z,h,e⟩ := h
  rw [e _ (by omega),e _ (by omega)]
  exact h.pair

structure Match (x y : Row) (r : Int) (t : Nat) (j : Int) (q b : Bool) : Prop where
  first : Drive x r t j q b
  other : Drive y r t j q (!b)
  low : ∀ i≤r, x i=y i

theorem Drive.compare (h : Drive x r t j q b) (le : r≤j) :
    Match x (Seal.edit x (slot j q)) r t j q b := by
  have gt := slot_gt q j
  refine ⟨h,?_,fun i hi => (if_neg (by omega) : Seal.edit x (slot j q) i=x i).symm⟩
  obtain ⟨z,h,e⟩ := h
  refine ⟨_,h.edit,fun i hi => ?_⟩
  rw [Seal.edit,Seal.edit,e _ hi]

theorem Match.quiet (h : Match x y r t j q b) (le : r≤j-13) (s : Nat) (hs : s≤8) :
    ∀ i≤r, moving x s i=moving y s i := by
  intro i hi
  apply before (j:=j+4) _ _ _ (by omega)
  intro z hz
  by_cases e : z≤r
  · exact h.low _ e
  obtain ⟨u,g,a⟩ := h.first
  obtain ⟨v,l,d⟩ := h.other
  rw [a _ (by omega),d _ (by omega)]
  by_cases k : z<j
  · rw [g.clear _ k,l.clear _ k]
  have eq (q b : Bool) (i : Fin 4) : (word q b).testBit i.val=(word q (!b)).testBit i.val := by
    decide +revert +kernel
  have w (q : Bool) : 4≤width q := by decide +revert
  have z' : z=j+↑(z-j).toNat := by omega
  rw [z',←g.head _ (by have := w q; omega),←l.head _ (by have := w q; omega)]
  exact eq q b ⟨(z-j).toNat,by omega⟩

theorem Match.next (h : Match x y r t j q b) (le : r≤j-13) :
    Match (moving x 8) (moving y 8) r (t+8) (j-13) (!q) (send q b) := by
  have e : (!send q b)=send q (!b) := by cases q <;> cases b <;> rfl
  exact ⟨h.first.next,by rw [e]; exact h.other.next,h.quiet le _ (by decide)⟩

theorem Match.go (h : Match x y r t j q b) (k : Nat) (le : r≤edge j k) :
    Match (moving x (8*k)) (moving y (8*k)) r (t+8*k) (edge j k)
      (turn q k) (carry q b k) := by
  induction k with
  | zero => simpa [turn,carry,edge]
  | succ k ih =>
    rw [edge_next] at le
    rw [Nat.mul_succ,moving_add,moving_add y,←Nat.add_assoc,edge_next,turn,carry]
    exact (ih (by omega)).next le

end Rule30.Quick.Seven.Library.Courier
