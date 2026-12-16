import Rule30.PentaContactRun

/-! One physical site-two report for every chosen rank and retry.
Quantifying over those installations is still external. -/
namespace Rule30.Penta.Contact
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable (c p : CTS.Program) (w : Word)

/-- Each event belongs to a separate prepared installation. -/
def event (n k : Nat) := Column.detects (mounted c p w n k)

theorem family (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧ event c p w m (rounds m)) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←Observer.cofinal c p w service live rounds cut]
  simp only [event,detects,Observer.actual]

theorem eventually :
    (∃i,∀m,i≤m → ∀k,event c p w m k) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←Observer.permanent_iff c p w,Observer.permanent]
  simp only [event,detects,Observer.actual]

theorem digits (P u : Tape) (n k : Nat) :
    event c (Binary.source P) (Binary.input u) n k ↔
      line (Binary.source P) (Binary.input u) n=[] :=
  detects ..

variable {d : Nat} (q : Fin d → Two.Instr (Fin d)) (s : Two.Config (Fin d))

def experiment := mounted Fixed.source Fixed.source (Fixed.input q s)

theorem fixed (n k : Nat) : Column.detects (experiment q s n k) ↔
    line Fixed.source (Fixed.input q s) n=[] := detects ..

theorem compiled : (∃i,∀m,i≤m → ∀k,Column.detects (experiment q s m k)) ↔
    Halts (Two.step q) (Two.stopped q) s :=
  (eventually Fixed.source Fixed.source (Fixed.input q s)).trans (Fixed.correct q s)

theorem retries (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧ Column.detects (experiment q s m (rounds m))) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (family Fixed.source Fixed.source (Fixed.input q s) service live rounds cut).trans
    (Fixed.correct q s)

end Rule30.Penta.Contact
