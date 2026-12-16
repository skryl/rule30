import Rule30.WatchHeadCanalMeterThirteenCycleClock

/-! Any lap of a continuing trace admits three independent
single-cell diagnostics. All clocks prior to each edit stay intact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Start Data)

def applyAt (y : Nat → Row) (t : Nat) (i : Int) (v : Bool) :=
  splice y t (trial (y t) i v)

def inlet (y : Nat → Row) (j : Nat) := applyAt y (date j) 6 false
def center (y : Nat → Row) (j : Nat) := applyAt y (date j+5) 1 true
def last (y : Nat → Row) (j : Nat) := applyAt y (date j+12) (-2) false

variable {y : Nat → Row} {x : Row} {p : Data} {t m : Nat} {i : Int} {v : Bool}

theorem applyAt.before (a : Waiting y) (h : t<m) :
    applyAt y m i v t (-3)=beat 3 t := by
  rw [applyAt,splice.left h];exact a.low t

theorem Waiting.inlet (a : Waiting y) (j : Nat) :
    Stop (inlet y j) j ∧ Miss (inlet y j) (date j+13) := by
  apply fromTwo
  · exact fun _ h => applyAt.before a h
  · rw [Cycle.inlet,applyAt,splice.same]
    exact (a.2 j).set true
  exact fun k => splice.after k

theorem Waiting.center (a : Waiting y) (j : Nat) :
    let z := center y j
    zero (z (date j+5))=solo ∧ one (z (date j+12))=[false] ∧
      two (z (date j+13))=[] ∧ Miss z (date j+13) := by
  apply fromZero
  · exact fun _ h => applyAt.before a h
  · rw [Cycle.center,applyAt,splice.same]
    refine ⟨?_,by simp [trial]⟩
    intro i
    rw [trial,if_neg (by omega)]
    exact ((a.1 (date j+5)).1.phase (u:=11) (by unfold date;omega)) i
  exact fun k => splice.after k

theorem Waiting.last (a : Waiting y) (j : Nat) :
    let z := last y j
    one (z (date j+12))=[false] ∧ two (z (date j+13))=[] ∧ Miss z (date j+13) := by
  apply finish
  · exact fun _ h => applyAt.before a h
  · rw [Cycle.last,applyAt,splice.same]
    exact (pairHigh ((a.1 (date j+12)).1.phase (by unfold date;omega))).set false
  rw [show date j+13=date j+12+1 by omega]
  exact splice.after 1

theorem block (a : Start x p) (t : Nat) : ¬alarm (Two.changed x false) t :=
  dormant (fun i _ => (a.reset i).1 3)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
