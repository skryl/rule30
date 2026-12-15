import Rule30.HiddenTileOakPulse

/-! A final marker with an infinite western continuation of period
101. At every future tick a sufficiently long finite marker lane
certifies the current sample. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)
open Ash (period probe sample)

def terminal : Row := fun i => Rearm.pad 1 (i+Rearm.pin 1)
def Last (x : Row) (b : Bool) := LeftEq x terminal ∧ x 0=(!b) ∧ x 1=true

def Base (x : Row) (a p : Int) := ∀i<a,x i=bit (p+i)

variable {x : Row} {b : Bool} {t n k : Nat}

theorem shift (n : Nat) (i : Int) :
    terminal (i-Rearm.pin n)=Rearm.pad n i := by
  rw [terminal,Rearm.pad,Rearm.pad]
  by_cases l : i<Rearm.stop n-17
  · rw [if_pos l,if_pos (by unfold Rearm.pin;omega),stock,stock]
    exact bit.same (by unfold Rearm.pin Rearm.stop;omega)
  rw [if_neg l,if_neg (by unfold Rearm.pin;omega)]
  congr 2
  unfold Rearm.pin;omega

theorem Last.feed (g : Last x b) (n : Nat) : Rearm.Feed (view x (-Rearm.pin n)) n := by
  constructor
  · intro i _ hi
    rw [view,g.1 _ (by omega),show -Rearm.pin n+i=i-Rearm.pin n by omega,shift]
  rw [view,show -Rearm.pin n+(Rearm.pin n+1)=1 by omega,g.2.2]

theorem Last.wave (g : Last x b) (t : Nat) : run x t (-23)=Oak.wave b t := by
  let n := t+1
  have v : view x (-Rearm.pin n) (Rearm.pin n)=(!b) := by
    rw [view,show -Rearm.pin n+Rearm.pin n=0 by omega,g.2.1]
  have e : run (view x (-Rearm.pin n)) t (probe n)=run x t (-23) := by
    rw [Fir.view_run,view,show -Rearm.pin n+probe n= -23 by unfold probe;omega]
  rw [←e,Oak.wave]
  split
  · rw [Ash.scanned (g.feed n) (by assumption),v]
  rw [Ash.passed (g.feed n) v (by unfold Rearm.elapsed;split <;> omega)
    (by unfold probe Rearm.pin Rearm.stop n;omega),stock,stock]
  exact bit.same (by unfold probe Rearm.pin Rearm.stop;omega)

theorem Last.base (g : Last (view x (-8697)) b) : Base x (-8799) 100 := by
  intro i hi
  have a := g.1 (8697+i) (by omega)
  rw [view,show (-8697:Int)+(8697+i)=i by omega,terminal,Rearm.pad,
    if_pos (by unfold Rearm.pin;omega),stock] at a
  exact a.trans (bit.same (by unfold Rearm.pin Rearm.stop;omega))

end Rule30.HiddenTile.Oak
