import Rule30.ForwardLoomSeamUnread

/-! A passive read of one frame boundary yields the complete
source queue and phase, including all earlier ordinary writes.
The two scans need only an upper bound on the finite input. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def tally : Word → Nat
  | [] => 0
  | b::u => b.toNat + tally u

def past (x : Row) (m : Nat) :=
  let s := spanTo x (20*m)
  history x s (s/20)

def read (x : Row) (m : Nat) :=
  entry (!(x 2)) (remaining (west x) m) (tally (past x m))

def frameAt (u v : Word) := seen u v (20*u.length)

theorem tally_one (u : Word) (b : Bool) : tally (u++[b])=tally u+b.toNat := by
  induction u with
  | nil => simp [tally]
  | cons a u ih => rw [List.cons_append,tally,ih,tally,Nat.add_assoc]

variable {u : Word} {q : Bool} {n : Nat}
    (h : Prefix u q n)
include h

theorem Prefix.amount : tally u=n := by
  induction h with
  | empty => rfl
  | snoc _ _ ih => rw [tally_one,ih]

theorem Prefix.saved (v : Word) {m : Nat} (l : u.length≤m) :
    past (frameAt u v) m=u := by
  have e : extent (frameAt u v) (20*u.length) := Seam.position (u++v) _
  rw [past,e.endAt (by omega),show 20*u.length/20=u.length by omega]
  exact h.catalogue v (Nat.le_refl _)

theorem Prefix.phase_at (v : Word) : (!(frameAt u v 2))=q := by
  obtain ⟨r,g,f⟩ := h.station
  rw [frameAt,seen,(f v).eq]
  have a : machine v r 2=(!q) := (bank_data g (script v)).2.1
  rw [a,Bool.not_not]

theorem Prefix.recovered (v : Word) {m : Nat} (l : (u++v).length≤m) :
    read (frameAt u v) m=entry q v n := by
  rw [List.length_append] at l
  rw [read,h.phase_at,h.saved _ (by omega),h.amount]
  exact congrArg (fun w => entry q w n) (h.unread v (by omega))

theorem Prefix.whole (v : Word) {m : Nat} (l : (u++v).length≤m) :
    read (frameAt u v) m=after (start (u++v)) (age (u++v) u n) :=
  (h.recovered v l).trans (h.path v).same.symm

end Rule30.ForwardLoom.Seam
