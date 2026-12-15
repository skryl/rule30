import Rule30.CompassBellApertureSevenSoundEnvelope

/-! Replacing just the marked appendant preserves every step
through the first mark, even when the mark never occurs. The new
seven-bit appendant reserves enough actual Queue time for delivery. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope
open Rotor.Front.Pair.Compass.Queue
open Flare.Focus.Path renaming state → sourceAt
open SparseTag (Bits)

def extend (q : Plan.Target) : CTS.Program where
  size := q.prog.size
  positive := q.prog.positive
  rules p := if p=q.mark then SparseTag.token (some true) else q.prog.rules p

def target (q : Plan.Target) : Plan.Target where
  prog := extend q
  mark := q.mark
  width := max q.width 7
  expands := by have := q.expands;omega
  fits := by
    intro i
    change (if i=q.mark then SparseTag.token (some true) else q.prog.rules i).length≤_
    split
    · exact Nat.le_max_right _ _
    exact Nat.le_trans (q.fits i) (Nat.le_max_left _ _)

def copy (q : Plan.Target) (s : CTS.Config q.prog) : CTS.Config (extend q) := ⟨s.phase,s.tape⟩

variable {q : Plan.Target} {w : Bits} {i : Nat}

theorem step {s : CTS.Config q.prog} (h : ¬q.marked s) :
    CTS.next (copy q s)=copy q (CTS.next s) := by
  cases s with
  | mk p tape =>
    cases tape with
    | nil => rfl
    | cons b z =>
      cases b
      · rfl
      have e : p≠q.mark := fun a => h ⟨a,rfl⟩
      simp only [copy,CTS.next,extend,if_neg e,if_true]

theorem history (h : ∀j<i,¬q.marked (sourceAt q.prog w j)) :
    sourceAt (extend q) w i=copy q (sourceAt q.prog w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Flare.Focus.Path.successor,Flare.Focus.Path.successor,ih (fun j u => h _ (by omega)),
      step (h _ (by omega))]

theorem equivalent (q : Plan.Target) (w : Bits) :
    Halts CTS.next (target q).marked (CTS.initial (extend q) w) ↔
      Halts CTS.next q.marked (CTS.initial q.prog w) := by
  constructor
  · rintro ⟨i,g⟩
    apply Classical.byContradiction
    intro h
    change (target q).marked (sourceAt (extend q) w i) at g
    rw [history (fun j _ e => h ⟨j,e⟩)] at g
    exact h ⟨i,g⟩
  rintro ⟨i,g⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∀j<i,¬q.marked (sourceAt q.prog w j)
    · refine ⟨i,?_⟩
      change (target q).marked (sourceAt (extend q) w i)
      rw [history h]
      exact g
    exact Classical.byContradiction fun a => h (fun j l e => a (ih j l e))

theorem cushion (h : (target q).marked (sourceAt (extend q) w i)) :
    4096≤body ((extend q).rules (sourceAt (extend q) w i).phase) := by
  rw [show (sourceAt (extend q) w i).phase=q.mark from h.1]
  change 4096≤body (if q.mark=q.mark then SparseTag.token (some true) else _)
  rw [if_pos rfl];decide +kernel

end Rule30.Watched.Control.Seven.Edge.Sound.Envelope
