import Rule30.WatchHeadCanalTowSignal

/-! Schedule a common western port at any one prescribed tick.
No cell on or above the input ray is changed by the construction.
The western exterior is the same plate at phase zero throughout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
open Quick.Seven.Library
open Steer.Back (repair restore lower)

def hops (t n : Nat) :=
  let k := (43*t+18)/19
  8+k+(95+59*t-k)%137+137*n

def port (t n : Nat) : Int := 19*↑(hops t n)+44
def entry (t n : Nat) : Int := port t n-↑t
def bound (t n : Nat) : Int := port t n-33-42*↑t

theorem length (t n : Nat) :
    8≤hops t n ∧ ↑t<bound t n ∧ (port t n+54-25*↑t)%137=0 := by
  simp only [bound,port,hops]
  omega

def dock (t n : Nat) (y : Row) : Row := fun i =>
  if i<port t n-33 then Steer.wall (port t n+54) i
  else if i<port t n then pad.testBit (i-(port t n-33)).toNat else y i

def stage (t n : Nat) (x : Row) :=
  Steer.Back.repair x t (port t n-1) (dock t n (run x t))

variable (t n : Nat) (x : Row)

theorem fixed (y : Row) (i : Int) (l : port t n≤i) : dock t n y i=y i := by
  rw [dock,if_neg (by omega),if_neg (by omega)]

private theorem matching :
    ∀ i>port t n-1,dock t n (run x t) i=run x t i :=
  fun i _ => fixed t n _ i (by omega)

theorem restore : run (stage t n x) t=dock t n (run x t) :=
  (Steer.Back.restore (matching t n x)).1

theorem upper (i : Int) (h : entry t n≤i) :
    stage t n x i=x i := by
  exact (Steer.Back.restore (matching t n x)).2 0 (by omega) i (by unfold entry at h;omega)

theorem lower (i : Int) (h : i<bound t n) :
    stage t n x i=Steer.wall 0 i := by
  have a := Steer.Back.lower (s:=port t n+54) (l:=port t n-33)
    (matching t n x) (fun j hj => if_pos hj) i h
  have q := (length t n).2.2
  rw [stage,a]
  unfold Steer.wall Steer.base
  congr 2
  omega

theorem quiet (u : Nat) (l : u<t) :
    ¬Steer.alarm.fires (run (stage t n x) u) := by
  apply Steer.blank (s:=0+25*↑u)
  intro i hi
  have e := (length t n).2.1
  rw [←Steer.run_wall]
  exact light_cone (fun k _ _ => lower t n x k (by omega))

theorem ready {a b : Bool} (g : Packet.Has (run x t) (port t n) 12 (pins a b)) :
    Ready (run (stage t n x) t) (port t n) a b := by
  rw [restore]
  constructor
  · exact fun i hi => if_pos hi
  · intro i hi
    rw [dock,if_neg (by omega),if_pos (by omega),
      show (port t n-33+↑i-(port t n-33)).toNat=i by omega]
  intro i hi
  rw [fixed _ _ _ _ (by omega),g i hi]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
