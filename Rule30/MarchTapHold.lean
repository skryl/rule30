import Rule30.MarchTapFrame

namespace Rule30.MovingReel.March.Tap
open Sand (Difference)
open Log (Tape Diff)
open Toggle (Plan Ready skip frame edge)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {x y z : Row} {a b d e : Bool} {u : Duo.Instruction} {i j k n : Nat}
variable {p : Plan} {h g : Tape} {r s : Int}

/-! First changed command and persistence under every later write. -/
theorem registered (w : Difference x y r) :
    Difference (station x 5) (station y 5) (r+195) := by
  rw [show r+195=r+↑(26*5:Nat)-position 5 by unfold position;omega]
  exact moved w (26*5) (position 5)

theorem override (w : d≠e) (x : Row) :
    Difference (Switch.set x d) (Switch.set x e) (-1) := by
  constructor
  · simpa [Switch.set] using w
  intro j l
  rw [Switch.set,Switch.set,if_neg (by omega),if_neg (by omega)]

theorem beyond (w : Difference x y r) (l : -1<r) (d e : Bool) :
    Difference (Switch.set x d) (Switch.set y e) r := by
  constructor
  · rw [Switch.set,Switch.set,if_neg (by omega),if_neg (by omega)]
    exact w.1
  intro j g
  rw [Switch.set,Switch.set,if_neg (by omega),if_neg (by omega)]
  exact w.2 _ g

theorem first (w : Diff h g i) (z : Row) (p : Plan) :
    Difference (drive z p h (i+1)) (drive z p g (i+1)) 194 := by
  rw [drive,drive,equal w.1 z p,act,act,show (194:Int)= -1+195 by decide]
  exact registered (override w.2 (ask (drive z p g i) (p i)))

theorem keeps (w : Difference x y r) (l : 0≤r) (u : Duo.Instruction) (d e : Bool) :
    Difference (act x u d) (act y u e) (r+1091+78*↑u.delay) := by
  rw [act,act,arrive,arrive]
  have f := moved w (618+52*u.delay) (-278-26*↑u.delay)
  have b := registered (beyond f (by omega) d e)
  rw [show r+↑(618+52*u.delay:Nat)-(-278-26*↑u.delay)+195=
    r+1091+78*↑u.delay by omega] at b
  exact b

def address (p : Plan) (k i : Nat) : Int := 194+↑(edge p k)-↑(edge p (i+1))

theorem advance (p : Plan) (k i : Nat) :
    address p (k+1) i=address p k i+1091+78*↑(p k).delay := by
  unfold address edge
  simp only [Toggle.elapsed,Toggle.shift,Toggle.time,Toggle.distance]
  omega

theorem prior (p : Plan) (k : Nat) (l : i<j) :
    address p k j < address p k i := by
  have h := (Toggle.edgeAdvance p (i+1) (j-i)).1
  rw [show i+1+(j-i)=j+1 by omega] at h
  unfold address;omega

theorem located (p : Plan) (l : i<k) : 194≤address p k i := by
  have h := (Toggle.edgeAdvance p (i+1) (k-(i+1))).1
  rw [show i+1+(k-(i+1))=k by omega] at h
  unfold address;omega

theorem lasting (z : Row) (p : Plan) (w : Diff h g i) (l : i<k) :
    Difference (drive z p h k) (drive z p g k) (address p k i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst i
      rw [address,Int.add_sub_cancel]
      exact first w z p
    rw [drive,drive,advance]
    have d := located p (show i<k by omega)
    exact keeps (ih (by omega)) (by omega) (p k) (h k) (g k)

end Rule30.MovingReel.March.Tap
