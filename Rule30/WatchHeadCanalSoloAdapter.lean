import Rule30.WatchHeadCanalSoloGate

/-! Schedule a common western port at any one prescribed tick.
No cell on or above the input ray is changed by the construction.
The western exterior is the same plate at phase zero throughout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
namespace Gate
open Quick.Seven.Library
open Steer.Back (repair restore lower)

def hops (t n : Nat) :=
  let k := (43*t+18)/19
  8+k+(70+59*t-k)%137+137*n

def port (t n : Nat) : Int := 19*↑(hops t n)+46
def entry (t n : Nat) : Int := port t n-↑t
def bound (t n : Nat) : Int := port t n-32-42*↑t

theorem length (t n : Nat) :
    8≤hops t n ∧ ↑t<bound t n ∧ (port t n+116-25*↑t)%137=0 := by
  simp only [bound,port,hops]
  omega

def dock (t n : Nat) (y : Row) : Row := fun i =>
  if i<port t n-32 then Steer.wall (port t n+116) i
  else if i<port t n then pad.testBit (i-(port t n-32)).toNat else y i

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
  have a := Steer.Back.lower (s:=port t n+116) (l:=port t n-32)
    (matching t n x) (fun j hj => if_pos hj) i h
  have q := (length t n).2.2
  rw [stage,a]
  unfold Steer.wall Steer.base
  congr 2
  omega

theorem ready : Ready (run (stage t n x) t) (port t n) (run x t (port t n)) := by
  rw [restore]
  constructor
  · exact fun i hi => if_pos hi
  · intro i hi
    rw [dock,if_neg (by omega),if_pos (by omega),
      show (port t n-32+↑i-(port t n-32)).toNat=i by omega]
  exact fixed _ _ _ _ (Int.le_refl _)

theorem rays (r : Nat) (i : Int) (l : entry t n+↑r≤i) :
    run (stage t n x) r i=run x r i :=
  light_cone (fun k lo _ => upper t n x k (by omega))

theorem preceding (r : Nat) (l : r<t) :
    run (stage t n x) r 0=Tow.Chime.beat r := by
  have e := (length t n).2.1
  rw [Tow.Chime.beat,show 25*↑r=(0:Int)+25*↑r by omega,←Steer.run_wall]
  exact light_cone (fun i _ _ => lower t n x i (by omega))

end Gate
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
