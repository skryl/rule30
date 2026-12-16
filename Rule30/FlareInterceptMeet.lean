import Rule30.FlareInterceptFlight

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

/-- One command every 572 ordinary ticks. The reader starts at −265,
then takes a 286-site step determined solely by the current cell. -/
def tickAt (j : Nat) := 572*j
def move (p : Int) (b : Bool) := if b then p-286 else p+286
def path (x : Row) : Nat → Int
  | 0 => -265
  | j+1 => move (path x j) (run x (tickAt j) (path x j))
def sample (x : Row) (j : Nat) := run x (tickAt j) (path x j)
def read (x : Row) (j : Nat) := decide (j%2=1) ^^ sample x j

def slot (m : Nat) := 4*m+1
def turn (m : Nat) := 2*m+1
def meet (m : Nat) := tickAt (turn m)
def seed (m : Nat) (v : Bool) := board (slot m) v
def outward (j : Nat) : Int := -265+286*↑j

variable (m : Nat) (j : Nat)

theorem shift (x : Row) : path x (j+1)=move (path x j) (sample x j) := rfl

theorem idleAt : run (seed m false) (tickAt j)=bare := by
  rw [seed,clear,tickAt,show 572*j=11*(52*j) by omega,Mill.Socket.returns]

theorem rest : run (seed m false) (tickAt j) (outward j)=false := by
  rw [idleAt,Mill.Socket.bare,same (j:=59) (by unfold outward;omega)]
  decide

theorem here (l : j≤slot m) :
    Arrival (run (seed m true) (tickAt j)) (slot m-j) :=
  moves (armed (slot m)) (west _) l

theorem ahead (l : j<turn m) :
    run (seed m true) (tickAt j) (outward j)=false := by
  have r := here m j (by unfold turn at l;unfold slot;omega)
  rw [r.1 (outward j) (by unfold turn at l;unfold outward point base slot;omega),
    same (j:=59) (by unfold outward point base;omega)]
  decide

theorem go (v : Bool) (l : v=true → j≤turn m) : path (seed m v) j=outward j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have z := ih (fun e => Nat.le_of_succ_le (l e))
    have h : sample (seed m v) j=false := by
      rw [sample,z]
      cases v
      · exact rest m j
      exact ahead m j (l rfl)
    rw [shift,z,h,move,if_neg (by decide)]
    unfold outward;omega

theorem meetAt : path (seed m true) (turn m)=point (slot m-turn m) := by
  rw [go m _ _ (by omega)]
  unfold outward point base slot turn;omega

theorem back (l : turn m≤j) (u : j≤slot m) :
    path (seed m true) j=point (slot m-j) := by
  induction j with
  | zero => unfold turn at l;omega
  | succ j ih =>
    by_cases f : j+1=turn m
    · rw [f];exact meetAt m
    have z := ih (by omega) (by omega)
    rw [shift,sample,z,(here m j (by omega)).2,move,if_pos rfl]
    unfold point base;omega

theorem incomingBit (l : turn m≤j) (u : j≤slot m) : sample (seed m true) j=true := by
  rw [sample,back m j l u]
  exact (here m j u).2

theorem ordinary (v : Bool) (l : v=true → j<turn m) : sample (seed m v) j=false := by
  rw [sample,go m j v (fun e => Nat.le_of_lt (l e))]
  cases v
  · exact rest m j
  exact ahead m j (l rfl)

theorem transit (v : Bool) (l : v=true → j≤slot m) :
    sample (seed m v) j=(v && decide (turn m≤j)) := by
  cases v
  · exact ordinary m j false (by simp)
  by_cases g : turn m≤j
  · rw [incomingBit _ _ g (l rfl),decide_eq_true g];rfl
  rw [ordinary m j true (by omega),decide_eq_false g];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
