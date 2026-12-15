import Rule30.CompassGrowthCounterRatesOrbit

/-!
The observer retains finite control and three positions. Two
positions retreat on every INC, one at either possible rate.
The actual zero write chooses one of them as the next probe.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon

structure Cursor extends Control where
  active : Int
  slow : Int
  quick : Int
  deriving DecidableEq, Repr

def cursor (n : Nat) (s : Task) : Cursor :=
  ⟨s.toControl,probe n s.remaining,probe n (2*s.receiver),probe n (4*s.receiver)⟩

def distance (n : Nat) (i : Int) := (edge n-i).toNat/143

def read (n : Nat) (c : Cursor) : Task :=
  ⟨c.toControl,(distance n c.active-c.pay.due)/(rate c.fast+1),distance n c.slow/2⟩

theorem measured (n k : Nat) : distance n (probe n k)=k := by
  unfold distance probe
  omega

theorem recovered (n : Nat) (s : Task) : read n (cursor n s)=s := by
  rw [read,cursor,measured,measured,Task.remaining]
  cases s with
  | mk q x y =>
    cases q with
    | mk d b p => cases b <;> simp [rate,Nat.mul_div_cancel_left]

def hop (b : Bool) : Nat := if b then 4 else 7

namespace Cursor

variable (c : Cursor)

def choose (b : Bool) := if b then c.quick else c.slow

def turn (n : Nat) (b : Bool) : Cursor :=
  ⟨⟨!c.back,b,.test⟩,c.choose b,edge n,edge n⟩

def march (b : Bool) : Cursor :=
  if c.pay=.test then
    ⟨⟨c.back,b,earn b⟩,c.active+143,c.slow,c.quick⟩
  else
    ⟨⟨c.back,b,c.pay.after⟩,c.active+143,c.slow-286,c.quick-572⟩

def settle (n : Nat) (b : Bool) := (edge n-c.choose (!b)).toNat+hop b

def sample (n : Nat) (z z' : Row) : Nat × Cursor :=
  let u := z' (out c.fast c.active)
  if test z c.fast c.active then (c.settle n u,c.turn n u) else (572,c.march u)

end Cursor

variable (n : Nat) (s : Task)

theorem turned (v : Bool) : (cursor n s).turn n v=cursor n (s.transfer v) := by
  cases v <;> simp [cursor,Cursor.turn,Cursor.choose,Task.transfer,Task.remaining,
    rate,Pay.due,probe]

theorem advanced (a : s.remaining≠0) :
    (cursor n s).march s.fast=cursor n (s.ordinary s.fast) := by
  rw [cursor,cursor,Cursor.march]
  dsimp only
  have e : probe n s.remaining+143=probe n (s.ordinary s.fast).remaining := by
    unfold probe;have := s.lower a;omega
  rw [e]
  by_cases g : s.pay=.test
  · rw [if_pos g];simp [Task.ordinary,g]
  rw [if_neg g]
  simp [Task.ordinary,g]
  all_goals unfold probe;omega

def lag := if s.remaining=0 then (cursor n s).settle n (!s.fast) else 572

theorem progress : 0<lag n s := by
  unfold lag Cursor.settle hop
  split
  · split <;> omega
  omega

theorem alignment {t : Nat} (l : t%11=phase s.fast) :
    (t+lag n s)%11=phase s.onward.fast := by
  rw [lag,Task.onward]
  split
  · cases b : s.fast <;>
      simp [Cursor.settle,Cursor.choose,cursor,probe,Task.transfer,b,phase,hop] at * <;> omega
  unfold Task.ordinary
  split <;> change (t+572)%11=phase s.fast <;> omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
