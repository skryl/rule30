import Rule30.PentaSpliceSignalBound
import Rule30.PentaSpliceSignalPulse

/-! Fold each three-way pulse back into a live register or an
absorbing empty tag tape. The test can be any truth table. -/
namespace Rule30.Penta.Splice.Signal
open Chime Chime.Source
set_option Elab.async false
variable {u : Source} {d : Bool} {i : Nat}

def bit (u : Source) (i : Nat) := (u.tape.code i).2
def mode (u : Source) (i : Nat) := (u.tape.code i).1

def update (u : Source) (i : Nat) : Option Bool → Option Bool
  | none => none
  | some c => if u.test (mode u i,c) then none else some (result (mode u i) c)

def advance (u : Source) (i : Nat) (s : Option Bool) :=
  update u i (tag s (wire (bit u i) s))

def live (u : Source) (d : Bool) : Nat → Option Bool
  | 0 => some d
  | i+1 => advance u i (live u d i)

theorem clear (h : u.Clear d i) : live u d i=some (u.tape.stateAt d i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [live,ih (fun j l => h j (by omega))]
    have q : u.test (mode u i,bit u i || u.tape.stateAt d i)=false := h i (by omega)
    change update u i (some (bit u i || u.tape.stateAt d i))=_
    rw [update,q,if_neg (by decide)]
    rfl

theorem dropped (h : live u d i=none) (k : Nat) : live u d (i+k)=none := by
  induction k with
  | zero => exact h
  | succ k ih => rw [←Nat.add_assoc,live,ih];rfl

theorem hit (u : Source) (d : Bool) (i : Nat) :
    live u d i=none ↔ CTS.halted (u.atStep d (2*i)) := by
  rw [Source.empty]
  induction i with
  | zero => simp [live]
  | succ i ih =>
    by_cases e : live u d i=none
    · obtain ⟨j,l,v⟩ := ih.mp e
      exact ⟨fun _ => ⟨j,by omega,v⟩,fun _ => dropped e 1⟩
    have h : u.Clear d i := by
      intro j g
      cases r : u.ring d j
      · rfl
      exact False.elim (e (ih.mpr ⟨j,g,r⟩))
    rw [live,clear h]
    change update u i (some (bit u i || u.tape.stateAt d i))=none ↔ _
    rw [update]
    change (if u.ring d i then none else some _)=none ↔ _
    constructor
    · intro v
      split at v
      next a => exact ⟨i,by omega,a⟩
      next => contradiction
    rintro ⟨j,l,v⟩
    by_cases q : j=i
    · subst j;rw [if_pos v]
    rw [h j (by omega)] at v;contradiction

theorem complete (u : Source) (d : Bool) :
    (live u d (2*u.r)).isNone=true ↔ Halts CTS.next CTS.halted (u.start d) := by
  rw [bounded,←hit]
  cases live u d (2*u.r) <;> simp

end Rule30.Penta.Splice.Signal
