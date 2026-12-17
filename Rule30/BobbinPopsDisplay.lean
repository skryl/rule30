import Rule30.BobbinPopsReader
import Rule30.BobbinLanesShow

/-! The six sites and the complete sampled slot bundle on surviving stationary runs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station

abbrev Signal := Word × Bool × Bool × Bool × Bool × Bool

def panel (x : Row) (p : Program) (n : Nat) (k : Nat) : Signal :=
  let j := k+1
  (Lanes.six x j,Station.head x j,secondSlot x j,thirdSlot x j,lastSlot x j,
    admit x (p (n+j)) j)

variable {x : Row} {p : Program} {n t h B M : Nat} {i : Value} {w : Word}

theorem panel.periodic (g : Station.Ready x p n i) (a : ¬detector.eventually x)
    (k : Nat) : panel x p n (k+3)=panel x p n k := by
  obtain ⟨u,v,z,d,e,f⟩ := Lanes.register g a (k:=k+1) (by omega)
  unfold panel
  dsimp only
  rw [show k+3+1=k+1+3 by omega,u,v,z,d,e,f]

theorem panel.limit (g : Station.Ready x p n i) (a : ¬detector.eventually x)
    (u : Growing w) (R : Reader Signal M) (b : R.Limit B)
    (d : Matches (R.output (panel x p n)) (read w t) h) :
    h<(read w t).ones.length+9*M*B := by
  have e := u.readerBound R (panel.periodic g a) (by decide) b d
  rwa [show 9*M*B=3*(M*3*B) by rw [Nat.mul_comm M 3,←Nat.mul_assoc,←Nat.mul_assoc]]

def observed (k : Nat) := Loop.window (run (Loop.initial false) (period*k))

theorem observed.actual (k : Nat) : observed k=Lanes.six Tag.base (k+1) := by
  rw [observed,Loop.initial,Loop.plain (Loop.holds 0).round,Loop.early,Loop.home,orbit,
    ←run_add,←run_add,Lanes.six]
  apply congrArg Loop.window
  apply congrArg (run Tag.base)
  unfold period;omega

theorem observed.periodic (k : Nat) : observed (k+3)=observed k := by
  have u : ¬detector.eventually Tag.base := by
    rintro ⟨t,l⟩
    obtain ⟨j,_,z⟩ := (Tag.baseReady.spatial t).mp l
    exact never _ _ z
  rw [observed.actual,observed.actual,show k+3+1=k+1+3 by omega,
    (Lanes.register Tag.baseReady u (k:=k+1) (by omega)).1]

theorem ordinaryGrowth : Growing (Loop.input 0 false) := by
  intro T L
  let k := 3*(L+T+1)
  have e := Loop.late 0 k
  refine ⟨Loop.tick 0 k,by unfold k at *;omega,?_⟩
  have w := Loop.sweep k
  dsimp only at w
  rw [w.2.1.2,w.2.2.1]
  unfold k;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
