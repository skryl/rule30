import Rule30.CompassGrowthCounterRacePairTagShiftColumnNineBound

/-!
The eight-bit temporal word 10100101 reports at the earliest
possible tick for site 8. The other decoder retains the four-one
alarm. Both conclusions include the initial partial register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Center.Reverse (word)

def eight (f : Signal) (t : Nat) := word (fun j => f (t+j.toNat)) 0 8
def shortFirst (f : Signal) (t : Nat) := eight f t=165 ∧ ∀u<t,eight f u≠165

variable {n k t : Nat} {f : Signal}

theorem discharge (f : Signal) (t : Nat) :
    token false f t=.empty ↔ eight f (t+1)=165 := by
  have e : nine f t/2=eight f (t+1) := by
    rw [nine,Center.Reverse.tail]
    apply Center.words_equal
    intro j _
    congr 1;omega
  have a : quick (nine f t)=3 ↔ eight f (t+1)=165 := by
    rw [quick,e]
    split
    · simp_all
    split <;> simp_all
    split <;> simp_all
  have b : ∀u : Nat,∀v : Bool,
      (match u with
        | 1 => Token.firstRead v
        | 2 => Token.secondRead v
        | 3 => Token.empty
        | _ => Token.idle)=Token.empty ↔ u=3 := by
    intro u v
    split <;> simp_all
  exact (b (quick (nine f t)) _).trans a

theorem live_not_empty (n k t : Nat) : expected (extra n k) t≠.empty := by
  rw [expected,extra_head]
  split <;> simp
  split <;> simp

theorem normal_not_empty (l : t<close n) : expected (finite n) t≠.empty := by
  rw [expected]
  split
  · rw [finite_head (by unfold close at l;unfold ordinal;omega)]
    simp
    split <;> simp
  decide

theorem signal_dry (n : Nat) (t : Nat) :
    earlier (finite n) (1+t)=signal (finite n) t := by
  rw [earlier,finite_row,signal,warm_dry,line,column,←run_add,warm92,column,
    show 92+(1+t)=93+t by omega]

theorem signal_wet (h : k≤n) (t : Nat) :
    earlier (extra n k) (1+t)=signal (extra n k) t := by
  rw [earlier,extra_row h,signal,warm_wet h,line,column,←run_add,warm92,column,
    show 92+(1+t)=93+t by omega]

theorem starts (a : ∀i<8,f i=cyclic (92+i)) : eight f 0≠165 ∧ four f 0=false := by
  have e : eight f 0=eight cyclic 92 := by
    apply Center.words_equal
    intro j l
    simp [a j l]
  rw [e,four,a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  decide +kernel

theorem initial_wet (h : k≤n) {i : Nat} (l : i<8) :
    earlier (extra n k) i=cyclic (92+i) := by
  rw [earlier,extra_row h]
  change line (wet n k) (92+i)=_
  rw [(marker h).pre _ (by unfold change;omega),beforeTurn,
    if_neg (by unfold change;omega)]
  exact (prior_bit (marker h).start (by unfold change;omega)).symm

theorem fast_first (n : Nat) : shortFirst (earlier (finite n)) (close n+1) := by
  constructor
  · rw [←discharge,nine_terminates (Nat.le_refl _),expected,
      if_pos (by unfold close;omega),show ordinal (close n)=8*block n by unfold ordinal close;omega,
      terminal]
    rfl
  intro t l
  cases t with
  | zero => exact (starts (fun _ b => unmoved (by omega))).1
  | succ t =>
    rw [Ne,←discharge,nine_terminates (by omega)]
    exact normal_not_empty (by omega)

theorem fast_quiet (h : k≤n) (t : Nat) : eight (earlier (extra n k)) t≠165 := by
  cases t with
  | zero => exact (starts (fun _ l => initial_wet h l)).1
  | succ t =>
    rw [Ne,←discharge,nine_continues h]
    exact live_not_empty _ _ _

theorem slow_first (n : Nat) : first (earlier (finite n)) (close n+8) := by
  have e (t : Nat) : four (earlier (finite n)) (1+t)=four (signal (finite n)) t := by
    rw [four,four,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    repeat' rw [signal_dry]
  constructor
  · rw [show close n+8=1+(close n+7) by omega,e]
    exact (onset n).1
  intro t l
  cases t with
  | zero => exact (starts (fun _ b => unmoved (by omega))).2
  | succ t =>
    rw [Nat.add_comm,e]
    exact (onset n).2 _ (by omega)

theorem slow_quiet (h : k≤n) : quiet (earlier (extra n k)) := by
  intro t
  cases t with
  | zero => exact (starts (fun _ l => initial_wet h l)).2
  | succ t =>
    rw [Nat.add_comm,four,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    repeat' rw [signal_wet h]
    exact forever h t

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
