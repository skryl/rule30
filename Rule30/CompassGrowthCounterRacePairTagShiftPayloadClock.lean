import Rule30.CompassGrowthCounterRacePairTagShiftPayloadLatch

/-!
At each tick with nine complete samples the first port alone
recognizes the start of a six-command group, its orientation,
or exhaustion. There are no spurious starts or early alarms.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
open Column (line nine direct Token ordinal expected eight four)

def tick (z : Row) (t : Nat) := direct false (nine (line z) t)

def pulse (t : Nat) (b : Bool) : Token :=
  if t%11=0 then .firstRead (!b) else if t%11=1 then .secondRead b else .idle

def tilted (n m : Nat) (b : Bool) (t : Nat) := b && decide (gap n m≤t)
def active (n m : Nat) (b : Bool) (t : Nat) := b=true ∨ t<stopTime n m

variable {n m t : Nat} {b : Bool} {v : Stream}

theorem dry_tick (a : room n m) (v : Stream) (l : t≤stopTime n m) :
    tick (boardFor n m false v) t=expected (finite n) (phaseIn m+t) := by
  have e := (total a).2
  have g : nine (line (boardFor n m false v)) t=
      nine (Column.earlier (finite n)) (phaseIn m+t) := by
    apply Column.nine_equal
    intro i h
    rw [dry_column v (by omega),Nat.add_assoc]
  rw [tick,g]
  exact Column.nine_terminates (t:=phaseIn m+t) (by omega) false

theorem wet_tick (a : room n m) (v : Stream) (t : Nat) :
    tick (boardFor n m true v) t=expected (extra n n) (phaseIn m+t) := by
  have g : nine (line (boardFor n m true v)) t=
      nine (Column.earlier (extra n n)) (phaseIn m+t) := by
    apply Column.nine_equal
    intro i _
    rw [wet_column a,Nat.add_assoc]
  rw [tick,g]
  exact Column.nine_continues (Nat.le_refl _) _ _

theorem clock (a : room n m) (v : Stream) (l : active n m b t) :
    tick (boardFor n m b v) t=pulse t (tilted n m b t) := by
  have g : (phaseIn m+t)%11=t%11 := by unfold phaseIn;omega
  have h : t%11<2 → (ordinal (phaseIn m+t))%2=t%11 := by
    unfold ordinal phaseIn;omega
  have e := initial a
  have u := (total a).2
  cases b with
  | false =>
    have d : t<stopTime n m := l.resolve_left (by decide)
    rw [dry_tick a v (by omega),expected,pulse,tilted,g]
    split
    · rename_i p
      rw [finite_head (by unfold close at u;unfold ordinal;omega),aligned,h p]
      rcases show t%11=0 ∨ t%11=1 by omega with w|w <;> rw [w] <;> rfl
    rw [if_neg (by omega),if_neg (by omega)]
  | true =>
    rw [wet_tick a v t,expected,pulse,tilted,g,extra_head]
    split
    · rename_i p
      rw [aligned,h p]
      by_cases b : gap n m≤t
      · rw [if_neg (by unfold ordinal;omega : ¬ordinal (phaseIn m+t)<4*block n),decide_eq_true b]
        rcases show t%11=0 ∨ t%11=1 by omega with w|w <;> rw [w] <;> rfl
      rw [if_pos (by unfold ordinal;omega : ordinal (phaseIn m+t)<4*block n),decide_eq_false b]
      rcases show t%11=0 ∨ t%11=1 by omega with w|w <;> rw [w] <;> rfl
    rw [if_neg (by omega),if_neg (by omega)]

theorem stops (a : room n m) (v : Stream) :
    tick (boardFor n m false v) (stopTime n m)=.empty := by
  rw [dry_tick a v (Nat.le_refl _),(total a).2,expected,if_pos (by unfold close;omega),
    show ordinal (close n)=8*block n by unfold ordinal close;omega,terminal]
  rfl

theorem alarm (a : room n m) (v : Stream) :
    Column.shortFirst (line (boardFor n m false v)) (stopTime n m+1) ∧
    Column.first (line (boardFor n m false v)) (stopTime n m+8) := by
  have e := (total a).2
  have f (t : Nat) (l : t≤stopTime n m+1) :
      eight (line (boardFor n m false v)) t=eight (Column.earlier (finite n)) (phaseIn m+t) := by
    apply Center.words_equal
    intro i h
    simp [dry_column (n:=n) (m:=m) v (t:=t+i) (by omega),Nat.add_assoc]
  have g (t : Nat) (l : t≤stopTime n m+8) :
      four (line (boardFor n m false v)) t=four (Column.earlier (finite n)) (phaseIn m+t) := by
    rw [four,four,dry_column v (by omega),dry_column v (by omega),
      dry_column v (by omega),dry_column v (by omega)]
    simp [Nat.add_assoc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [f _ (by omega),←Nat.add_assoc,e]
    exact (Column.fast_first n).1
  · intro t l
    rw [f _ (by omega)]
    exact (Column.fast_first n).2 _ (by omega)
  · rw [g _ (by omega),←Nat.add_assoc,e]
    exact (Column.slow_first n).1
  intro t l
  rw [g _ (by omega)]
  exact (Column.slow_first n).2 _ (by omega)

theorem silent (a : room n m) (v : Stream) (t : Nat) :
    eight (line (boardFor n m true v)) t≠165 ∧
    four (line (boardFor n m true v)) t=false := by
  have f : eight (line (boardFor n m true v)) t=
      eight (Column.earlier (extra n n)) (phaseIn m+t) := by
    apply Center.words_equal
    intro i _
    simp [wet_column a,Nat.add_assoc]
  rw [f,four,wet_column a,wet_column a,wet_column a,wet_column a]
  refine ⟨Column.fast_quiet (Nat.le_refl _) _,?_⟩
  simpa [four,Nat.add_assoc] using Column.slow_quiet (Nat.le_refl n) (phaseIn m+t)

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
