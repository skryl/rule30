import Rule30.QuickLibrarySteerPicketRun

namespace Rule30.Quick.Seven.Library.Steer.Picket
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! With the base command an actual input at site 12
propagates through site 9 at tick 4 to site 2 at tick 48.
The second command gates two raw input bits by OR. -/

def seed (s a b : Bool) (u : Row) : Row := fun i =>
  if i<0 then stock i else if i<26 then (code s a b).testBit i.toNat else u (i-26)

def answer (x : Row) (d : Nat) :=
  if d=255 then ∀t,¬alarm x t else alarm x (4*d) ∧ ∀t<4*d,¬alarm x t

theorem loaded (s a b : Bool) (u : Row) : Loaded (seed s a b u) s a b := by
  constructor
  · intro i l
    by_cases e : i<0
    · rw [seed,if_pos e]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> cases s <;>
      cases a <;> cases b <;> rfl
  intro i l
  rw [seed,if_neg (by omega),if_pos (by omega),show (0+↑i:Int).toNat=i by omega]

variable {x : Row} {s a b : Bool} {d : Nat}

theorem Node.result (h : Node x d) (l : d≤255) : answer x d := by
  unfold answer
  split
  · next e =>
    subst d
    intro t
    exact h.head.beforeTrip (h.never (t+1)) _ (by omega)
  exact h.head.first (h.tripAt (by omega))

theorem Loaded.compare (h : Loaded x s a b) (e : Bool) :
    run x 4 9=pin s a b ∧ answer (setPin (run x 4) e) (wait s a b e) := by
  obtain ⟨_,_,_,_,p,n⟩ := h.begin e
  exact ⟨p,n.result (by cases s <;> cases a <;> cases b <;> cases e <;> decide)⟩

theorem Loaded.plain (h : Loaded x s a b) :
    let d := wait s a b false
    answer x (if d=255 then 255 else d+1) := by
  obtain ⟨q,_,_,_,_,n⟩ := h.begin false
  rw [show setPin (run x 4) false=run x 4 by funext i;simp [setPin]] at n
  dsimp only
  by_cases e : wait s a b false=255
  · rw [e] at n ⊢
    change ∀t,¬alarm x t
    intro t
    have g : quiet x (t+1) := by
      intro k l
      cases k with
      | zero => exact q
      | succ k =>
        rw [show 4*(k+1)=4+4*k by omega,run_add]
        exact n.never t k (by omega)
    exact h.head.beforeTrip g _ (by omega)
  have l : wait s a b false<254 := by
    cases s <;> cases a <;> cases b <;> first | decide | contradiction
  rw [if_neg e,answer,if_neg (by omega)]
  exact h.head.first (trip.prev q (n.tripAt (by omega)))

theorem Loaded.single (h : Loaded x false a b) :
    answer x (if a then 12 else 255) ∧
      answer (setPin (run x 4) true) (if a then 255 else 11) := by
  cases a <;> exact ⟨h.plain,(h.compare true).2⟩

theorem Loaded.disjunction (h : Loaded x true a b) :
    answer x (if a then (if b then 17 else 12) else if b then 9 else 255) ∧
      answer (setPin (run x 4) true) 255 := by
  cases a <;> cases b <;> exact ⟨h.plain,(h.compare true).2⟩

end Rule30.Quick.Seven.Library.Steer.Picket
