import Rule30.FlareBobbinEntrance

/-! Every input has an injective FIFO installation on fixed backgrounds. The receiver is created on that same orbit. Equality of the two tests still needs a physical sender. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {c : Clock} {s y : Memory} {k i j t n : Nat}

open Ruler (frame)
open Resend.Rise (Route)
open Port (Rest)

def exchange (z : Nat) := z/8%8+8*(z%8)+64*(z/64)

def fuel (s : Memory) := 0xfad99e78 + 2^32*(0xeb ^^^ exchange (value s))
def board (n : Nat) (s : Memory) := Rounds.install n (fuel s)
def code (n : Nat) := Rounds.code n (fun w => fuel (scan 0 w))

theorem placed (n : Nat) (w : Word) :
    (code n).row w=board n (scan 0 w) := Rounds.encoded ..

theorem top (n : Nat) (s : Memory) : Top (board n s) (site n) (fuel s) :=
  Rounds.initial n _

theorem decode (s : Memory) : exchange (0xeb ^^^ (fuel s>>>32))=value s := by
  have e : fuel s>>>32=0xeb ^^^ exchange (value s) := by
    rw [fuel,Nat.shiftRight_eq_div_pow]
    omega
  rw [e,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have inv (x : Nat) : exchange (exchange x)=x := by
    have s : x/8/8=x/64 := by rw [Nat.div_div_eq_div_mul]
    have g : exchange x%8=x/8%8 := by unfold exchange;omega
    have f : exchange x/8=x%8+8*(x/64) := by unfold exchange;omega
    have h : exchange x/64=x/64 := by unfold exchange;omega
    rw [exchange,g,f,h]
    omega
  exact inv _

theorem uniqueBoard (h : board n s=board n y) : s=y := by
  have p : fuel s=fuel y := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [←top n s i,←top n y i,h]
  apply unique
  rw [size,size,←decode s,←decode y,p]

theorem socket (n : Nat) (s : Memory) : Socket (board n s) (site n) :=
  ⟨Rounds.base n (fuel s),(Rounds.packed (top n s) 30).trans (by unfold fuel launchKey;omega)⟩

theorem built (n : Nat) (s : Memory) :
    Rest (run (board n s) 29) (site (n+1)) := (socket n s).build

theorem returns (n : Nat) (s : Memory) :
    ∀ i≥site n+↑((fuel s).log2+1), frame (board n s) (2^0) i=board n s i := by
  have h (i : Int) (hi : i≥site n+↑((fuel s).log2+1)) : board n s i=false := by
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
    rw [top n s]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro i hi
  change run (board n s) 1 (i+1)=_
  rw [run,Rule30.step,run,h _ (by omega),h _ (by omega),h _ (by omega),h _ hi];rfl

def clock (n : Nat) (s : Memory) :=
  Rounds.clock n (fuel s) 0 ((fuel s).log2+1) (age 0 s) (returns n s)

theorem physical (n : Nat) (s : Memory) (i : Int) :
    (clock n s).row t i=run (board n s) t (i+↑t) := by
  change frame (board n s) (1*t) i=_
  rw [Nat.one_mul];rfl

theorem link (n : Nat) (w : Word) :
    let x := (code n).row w
    let c := clock n (scan 0 w)
    x=c.x ∧ Rest (run x 29) (site (n+1)) ∧
      ((∃ t,HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source w t=[]) ↔ stopped c) ∧
      (Column.detects x ↔ Resend.Rise.Route (run x 29) (n+1)) := by
  dsimp only
  rw [placed]
  refine ⟨rfl,built ..,halt _ rfl,?_⟩
  have h := socket n (scan 0 w)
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

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin
