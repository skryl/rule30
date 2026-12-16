import Rule30.FlareResidueVisit
import Rule30.FlareBobbinLoad

/-! Place the sparse queue and a stationary receiver on one orbit.
The external report and the physical receiver have separate contracts. -/
namespace Rule30.TagResidue

open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Bobbin (Socket launchKey)
open Ruler (frame)
open Fast (Top)
open Port (Rest)
open HiddenTile.Ivy.Fifo (Word)
variable {p : CTS.Program} {s y : State p} {t n : Nat}

def fuel (s : State p) := 0xfad99e78 + 2^32*size s
def board (n : Nat) (s : State p) := Rounds.install n (fuel s)
def code (p : CTS.Program) (n : Nat) := Rounds.code n (fun w => fuel (launch p w))

theorem placed (n : Nat) (w : Word) :
    (code p n).row w=board n (launch p w) := Rounds.encoded ..

theorem top (n : Nat) (s : State p) : Top (board n s) (site n) (fuel s) :=
  Rounds.initial n _

theorem decode (s : State p) : fuel s>>>32=size s := by
  rw [fuel,Nat.shiftRight_eq_div_pow]
  omega

theorem uniqueBoard (h : board n s=board n y) : s=y := by
  have p : fuel s=fuel y := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [←top n s i,←top n y i,h]
  apply unique
  rw [←decode s,←decode y,p]

theorem socket (n : Nat) (s : State p) : Socket (board n s) (site n) :=
  ⟨Rounds.base n (fuel s),(Rounds.packed (top n s) 30).trans (by unfold fuel launchKey;omega)⟩

theorem built (n : Nat) (s : State p) :
    Rest (run (board n s) 29) (site (n+1)) := (socket n s).build

theorem returns (n : Nat) (s : State p) :
    ∀ i≥site n+↑((fuel s).log2+1), frame (board n s) (2^0) i=board n s i := by
  have h (i : Int) (hi : i≥site n+↑((fuel s).log2+1)) : board n s i=false := by
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
    rw [top n s]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro i hi
  change run (board n s) 1 (i+1)=_
  rw [run,Rule30.step,run,h _ (by omega),h _ (by omega),h _ (by omega),h _ hi];rfl

def clock (n : Nat) (s : State p) :=
  Rounds.clock n (fuel s) 0 ((fuel s).log2+1) (age 0 s) (returns n s)

theorem physical (n : Nat) (s : State p) (i : Int) :
    (clock n s).row t i=run (board n s) t (i+↑t) := by
  change frame (board n s) (1*t) i=_
  rw [Nat.one_mul];rfl

def heard (n : Nat) (p : CTS.Program) (w : Word) :=
  Report (clock n (launch p w)) p (launch p w).ones.length

theorem observe (n : Nat) (p : CTS.Program) (w : Word) :
    heard n p w ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  (certified (s:=launch p w) rfl).trans (exhaustion p w)

def route (n : Nat) (p : CTS.Program) (w : Word) :=
  Resend.Rise.Route (run ((code p n).row w) 29) (n+1)

theorem link (n : Nat) (p : CTS.Program) (w : Word) :
    Column.detects ((code p n).row w) ↔ route n p w := by
  unfold route
  rw [placed]
  have h := socket n (launch p w)
  rw [Column.equivalence h.rest.ready.armed,←Resend.Rise.route h.build,
      Column.equivalence h.build.ready.armed]
  constructor
  · rintro ⟨i,u⟩
    by_cases l : i≤29
    · exact False.elim (h.quiet l u)
    exact ⟨i-29,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact u⟩
  rintro ⟨i,u⟩
  rw [←run_add] at u
  exact ⟨_,u⟩

end Rule30.TagResidue
