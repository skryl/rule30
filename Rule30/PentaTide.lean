import Rule30.FlareTidepoolNor
import Rule30.PentaBinary

/-! Three literal switches feed a five-rule queue. Tail bits
can include arbitrarily many active erasers in any positions
permitted by the scan. This sublanguage never calls rule four. -/
namespace Rule30.Penta.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (Word header raw nor)
open ForwardLoom.Bobbin.Fifo (scan)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable (P : Tape) (a b c : Bool) (w : Word) (k n : Nat)

def Tail (w : Word) := ∃k : Nat, scan 0 w=⟨0,List.replicate (5*k) 3⟩
def tape := header a b c++w
def count := a.toNat+b.toNat+c.toNat
def core (n : Nat) : Tape := List.replicate n 0
def erasers (k : Nat) : Tape := List.replicate (5*k) 3
def state (n k : Nat) : State := ⟨0,core n++erasers k⟩

theorem header_scan : scan 0 (header a b c)=⟨0,core (count a b c)⟩ := by
  decide +revert +kernel

theorem read (h : scan 0 w=⟨0,erasers k⟩) :
    scan 0 (tape a b c w)=state (count a b c) k := by
  rw [tape,scan.append,header_scan]
  simp only [h];rfl

theorem erase : send P 0 (erasers k)=⟨0,[]⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have f : erasers (k+1)=List.replicate 5 3++erasers k := by
      rw [erasers,erasers,Nat.mul_succ]; rfl
    rw [f,send.append]
    change send P 0 (erasers k)=_
    exact ih

theorem loop : send P 0 (core n)=⟨0,core n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have f : core (n+1)=0::core n := List.replicate_succ
    rw [f,send]
    change pre [0] (send P 0 (core n))=_
    rw [ih]
    rfl

theorem step : turn P (state n k)=state n 0 := by
  change send P 0 (core n++erasers k)=_
  rw [send.append,loop]
  change pre (core n) (send P 0 (erasers k))=_
  rw [erase]
  rfl

theorem stable (j : Nat) : turns P (state n k) (j+1)=state n 0 := by
  induction j with
  | zero => exact step ..
  | succ j ih => rw [turns,ih,step]

theorem drained : drains P (state n k) ↔ n=0 := by
  constructor
  · rintro ⟨j,g⟩
    cases j with
    | zero =>
      change core n++erasers k=[] at g
      simpa [core] using (List.append_eq_nil_iff.mp g).1
    | succ j =>
      rw [stable] at g
      simpa [state,core,erasers] using g
  intro g
  refine ⟨1,?_⟩
  rw [stable,g]
  rfl

end Rule30.Penta.Tide
