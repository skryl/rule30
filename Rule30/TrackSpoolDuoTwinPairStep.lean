import Rule30.TrackSpoolDuoTwinPair

/-! The second pass conditionally adds the untouched register's
parity. Its condition uses the low bit already present in the
physical register. The end table depends only on the old PC and
the two bits, and works for every pair of instructions. -/
namespace Rule30.TrackSpool.Duo.Twins.Pair
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def dest (q : Fin n) (b : Bool) := Twin.dest q b (p q)
def down (q : Fin n) := decide (Twin.mode (p q)=.prefix)
def same (q : Fin n) (b : Bool) := decide (Twin.axis (p (dest p q b))=Twin.axis (p q))
def slots (q : Fin n) (u v : Twin.Bank) := script (Twin.axis (p q)) (down p q) (same p q) u v
def after (q : Fin n) (r : Q) := dest p (dest p q r.lo) r.hi
def stop (q : Fin n) (r : Q) := decide (Twin.mode (p (after p q r))=.halt)
def pairValue : Q := ⟨tested p s,tested p (Two.step p s)⟩

theorem chosen : dest p s.pc (tested p s)=(Two.step p s).pc := by
  rw [dest,tested,Two.step]
  cases h : p s.pc <;> simp [Twin.dest,Twin.value,Twin.axis]
  · split <;> simp_all
  · split <;> simp_all

theorem nextValue (d : Bool) (l : ¬Two.stopped p s) :
    decide (Twin.value (Two.step p s) d=0)=
      if d=Twin.axis (p s.pc) then down p s.pc && decide (Twin.value s d-1=0)
      else decide (Twin.value s d=0) := by
  unfold Two.stopped at l
  rw [down,Two.step]
  cases h : p s.pc <;> cases d <;> simp [Twin.mode,Twin.axis,Twin.value] at *
  all_goals first | contradiction | split <;> simp <;> omega

theorem updated (l : ¬Two.stopped p s) :
    let d := Twin.axis (p s.pc)
    let b := tested p s
    (if same p s.pc b then down p s.pc && decide (Twin.value s d-1=0)
      else decide (Twin.value s (!d)=0))=tested p (Two.step p s) := by
  let q := (Two.step p s).pc
  have h := nextValue p s (Twin.axis (p q)) l
  dsimp only [same]
  rw [chosen]
  have k : tested p (Two.step p s)=decide (Twin.value (Two.step p s) (Twin.axis (p q))=0) := rfl
  rw [k,h]
  change (if decide (Twin.axis (p q)=Twin.axis (p s.pc)) then _ else _)=_
  cases Twin.axis (p q) <;> cases Twin.axis (p s.pc) <;> rfl

variable {u v : Twin.Bank}

theorem run (a : Twin.Fit s u) (b : Twin.Fit s v) (l : ¬Two.stopped p s) :
    Bank.scan Bank.zero (slots p s.pc u v)=pairValue p s := by
  rw [slots,pair a b]
  exact congrArg (Quad.Q.mk (tested p s)) (updated p s l)

theorem destination : after p s.pc (pairValue p s)=(Two.step p (Two.step p s)).pc := by
  simp only [after,pairValue,chosen]

theorem halted : stop p s.pc (pairValue p s)=true ↔ Two.stopped p (Two.step p (Two.step p s)) := by
  rw [stop,destination,decide_eq_true_eq,Two.stopped]
  cases p (Two.step p (Two.step p s)).pc <;> simp [Twin.mode]

end Rule30.TrackSpool.Duo.Twins.Pair
