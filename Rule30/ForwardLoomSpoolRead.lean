import Rule30.ForwardLoomSpoolClock

/-! One age-zero parser for every input at the given length.
The initial address can be found by a bounded search together
with the entire original unextended word. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision comparison position)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fold (mount selected)
open Ruler (frame)

def read (n : Nat) (x : Row) (j : Nat) (v : Word) :=
  ((mount n).ref0 (selected n)).parse ((mount n).view x) j v

namespace Past
variable {n : Nat} {w v : Word}

theorem restored (p : Past n w) :
    Fold.initial n (older n w)+date n w=Fold.cycle n+launch (address n w) w := by
  rw [date,←Nat.add_assoc,Fold.aligned n p.positive p.former,Nat.add_assoc,p.startAge]

theorem initial (p : Past n w) :
    code.row w=(Fold.reader n (older n w)).row (date n w) := by
  rw [p.installed,mounted,Clock.row,Fold.rateBase];rfl

theorem reverse (p : Past n w) (j : Nat) (v : Word) (r : j≤12*n) (l : v.length≤size n) :
    read n (code.row w) j v=true ↔ j=address n w ∧ v=w := by
  have g : precision j v≤Spark.rank (Fold.index n) := by
    have := Spark.Source.popSmall n;have := p.positive
    unfold precision Spark.rank Fold.index size at *;omega
  have a : 2^(precision j v)∣Fold.cycle n := Nat.pow_dvd_pow 2 (by unfold Spark.rank at g;omega)
  rw [Spool.read,p.initial,Fold.reader,(mount n).parse _ _ _ _ _ g,p.restored,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd a,Nat.zero_add,Nat.mod_mod]
  constructor
  · intro e
    have h := Rotor.Front.Pair.Compass.Queue.Fast.position e
    subst j
    exact ⟨rfl,((comparison ..).mp e).symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem small (p : Past n w) : address n w≤12*n := by
  have := p.high;unfold address;omega

theorem faithful (p : Past n w) (q : Past n v) (e : code.row w=code.row v) : w=v := by
  have g := (p.reverse (address n w) w p.small (Nat.le_of_eq p.current)).mpr ⟨rfl,rfl⟩
  rw [e] at g
  exact ((q.reverse _ _ p.small (Nat.le_of_eq p.current)).mp g).2

end Past
end Rule30.ForwardLoom.Spool
