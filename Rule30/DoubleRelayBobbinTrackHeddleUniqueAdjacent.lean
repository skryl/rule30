import Rule30.DoubleRelayBobbinTrackHeddleUniqueFeed

/-! For a dyadic Queue clock, two adjacent full-turn contacts would
have to be eleven first-rank cycles apart. The western discrepancy
forces a smaller separation, independently of the launch times. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open HiddenTile.Fir (view view_run)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Post

def stride (c : Clock) (k : Nat) := c.P*2^(3*k+1)

variable {c : Clock} {k u v : Nat} {i q : Int}

theorem eight (c : Clock) (k : Nat) : stride c (k+1)=8*stride c k := by
  rw [stride,stride,show 3*(k+1)+1=3*k+1+3 by omega,Nat.pow_add,show 2^3=8 by rfl]
  ac_rfl

private theorem oddFactor (n r : Nat) (h : 11∣2^n*r) : 11∣r := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    exact ih (by omega)

theorem spacing (h : At c.x u i) (g : At c.x v i) (l : u<v)
    (m : ∃a,c.P=2^a) (a : stride c k∣u) (b : stride c k∣v) :
    11*stride c k≤v-u := by
  have r := aligned h g (by omega)
  obtain ⟨t,f⟩ := Nat.dvd_sub b a
  obtain ⟨z,p⟩ := m
  have d : 11∣v-u := by omega
  rw [f,stride,p,←Nat.pow_add] at d
  have g := oddFactor _ _ d
  have e : 0<t := by
    apply Nat.pos_of_ne_zero
    intro c
    rw [c,Nat.mul_zero] at f
    omega
  rw [f,Nat.mul_comm (stride c k)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem adjacent (h : At c.x u i)
    (g : At c.x v (position c (3*(k+1)+1) v-q)) (l : u<v)
    (m : ∃a,c.P=2^a) (a : stride c k∣u) (b : stride c k∣v) :
    3*↑(stride c k)≤q+8 := by
  have e := site h g
  rw [←e] at g
  have f := spacing h g l m a b
  have p := tap h (3*(k+1)+1)
  rw [show c.P*2^(3*(k+1)+1)=8*stride c k from eight _ _] at p
  unfold position at e
  omega

theorem nextContact (h : At c.x u i)
    (g : At c.x v (position c (3*(k+1)+1) v-q)) (l : u<v)
    (m : ∃a,c.P=2^a) (a : stride c k∣u) (b : stride c (k+1)∣v) :
    3*↑(stride c k)≤q+8 := by
  apply adjacent h g l m a
  rw [eight] at b
  exact Nat.dvd_trans (Nat.dvd_mul_left _ _) b

theorem fullTurn (c : Clock) (j : Nat) (w : Word) :
    2^(j+1)∣launch j w+skip j false+Resume.wait c j := by
  have d : 2^(j+1)∣launch j w+skip j false := by
    refine ⟨body w/2+2,?_⟩
    rw [formula,skip,if_neg (by decide),Nat.pow_succ,
      show 2^j*2*(body w/2+2)=2^j*(2*(body w/2)+4) by
        rw [Nat.mul_assoc,Nat.mul_add],twice]
    rw [Nat.mul_add,Nat.mul_add]
    omega
  apply Nat.dvd_add d
  rw [Resume.wait,TrackChime.Cycle.pause,Resume.extra]
  exact Nat.dvd_add (Nat.dvd_mul_right _ _)
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _))

theorem snapped {p : CTS.Program} {w : Word} (c : Clock) (h : Reader.Live p w) (k : Nat) :
    stride c k ∣ Reader.tick c p w k := by
  rw [Reader.date _ h,stride]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) (fullTurn c _ _)

theorem feed {p : CTS.Program} {w : Word} (h : Reader.Live p w)
    (k : Nat) (s : Feed.Plug) {v : Nat} (l : Feed.date p w k<v)
    (b : stride (Feed.clock p w k s) (k+1)∣v) (u : q≤34) :
    ¬At (Feed.clock p w k s).x v
      (position (Feed.clock p w k s) (3*(k+1)+1) v-q) := by
  intro g
  let c := Feed.clock p w k s
  have a : stride c k∣Feed.date p w k := by
    rw [←(Feed.placed k s h).1]
    exact snapped _ h _
  have z := nextContact (station k s p w) g l ⟨Reader.exponent p w,rfl⟩ a b
  have f : 16777216≤stride (Feed.clock p w k s) k := Nat.le_trans (Reader.scale p w)
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  omega

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
