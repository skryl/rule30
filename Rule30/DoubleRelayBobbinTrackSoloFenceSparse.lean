import Rule30.DoubleRelayBobbinTrackSoloFencePulse
import Rule30.Center

/-! Each sensing interval consumes at least an exponential in the previous
horizon. In particular, every positive station has a nonperiodic tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Pulse
open Post.Reader
open Post.Reader.Jobs (service accepts payload)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxHeartbeats 1800000

open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Post.Resume (gap increase group)

variable {s : Job}

theorem depth (p : Stage s) : 3*p.beginAt+274 ≤ p.depth := by
  have a := Post.Resume.depth p.clock (3*p.rank+1)
  rw [show p.clock.d=38 from rfl] at a
  have b := p.margin.2
  unfold Stage.ray at b
  have := p.extent
  omega

theorem duration (p : Stage s) :
    140*2^(3*p.rank)+140*p.depth ≤ p.tick := by
  have a : _≤p.tick := (interval p.clock s.live p.rank).1
  have b := Post.Resume.gap_le p.clock p.rank
  have d := p.margin.2
  rw [Stage.ray,Clock.tap,show p.clock.d=38 from rfl] at d
  have g : 2^(3*p.rank)≤group p.clock p.rank :=
    Nat.le_mul_of_pos_left _ p.clock.positive
  unfold gap at b
  omega

theorem span (p : Stage s) :
    2^(3*(p.beginAt+100)) + 837*p.beginAt + 76000 ≤ p.receipt := by
  have g := duration p
  have h := depth p
  have l := p.extent
  have u : 2^(3*(p.beginAt+100))≤(2:Nat)^(3*p.rank) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have := p.room
  rw [p.release]
  omega

theorem apart (s : Job) {n m : Nat} (l : n<m) :
    2^(3*(s.receipt n+102)) + 837*s.receipt n + 76000 ≤ s.receipt m := by
  have b := (s.increases (show n+1≤m from l)).1
  have := (s.reach n).2
  have g : 2^(3*(s.receipt n+102)) ≤ (2:Nat)^(3*((s.stage m).beginAt+100)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h : _≤s.receipt m := span (s.stage m)
  omega

variable (a : Jobs.Job)

theorem separated {t u : Nat} (l : t<u) (x : alarm (seed a) t) (y : alarm (seed a) u) :
    2^(3*(t+103)) + 837*t + 76000 ≤ u := by
  obtain ⟨n,e,_⟩ := (origin a t).mp x
  obtain ⟨m,f,_⟩ := (origin a u).mp y
  rcases Nat.lt_trichotomy n m with h|rfl|h
  · have g := apart (unit a 0) h
    rw [←e,←f,show t+1+102=t+103 by omega] at g
    omega
  · omega
  · have g := apart (unit a 0) h
    have r := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) g
    omega

theorem growing {t u : Nat} (l : t<u) (x : alarm (seed a) t) (y : alarm (seed a) u) :
    837*t+76000 ≤ u :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) (separated a l x y)

theorem aperiodic (h : Two.CM.Terminates a.1 a.2) (T p : Nat) (l : 0<p) :
    ¬Center.Repeats (seed a) 11 T p := by
  intro r
  obtain ⟨t,b,x⟩ := (fixed a (T+p)).mpr h
  have y : alarm (seed a) (t+p) := by
    rw [alarm,show t+p+1=t+1+p by omega,show t+p+2=t+2+p by omega,
      r t (by omega),r (t+1) (by omega),r (t+2) (by omega)]
    exact x
  have f := growing a (by omega) x y
  omega

/-- Eventual periodicity of the indicator of 000 itself characterizes
the nonhalting branch, independently of other patterns in the column. -/
theorem rhythm : (∃ T p : Nat, 0<p ∧ ∀t≥T, (alarm (seed a) (t+p) ↔ alarm (seed a) t))
    ↔ ¬Two.CM.Terminates a.1 a.2 := by
  constructor
  · rintro ⟨T,p,l,r⟩ h
    obtain ⟨t,b,x⟩ := (fixed a (T+p)).mpr h
    have f := growing a (Nat.lt_add_of_pos_right l) x ((r t (by omega)).mpr x)
    omega
  · intro no
    have neg (t : Nat) : ¬alarm (seed a) t := fun h => no ((fixed a t).mp ⟨t,Nat.le_refl _,h⟩)
    exact ⟨0,1,by decide,fun t _ => iff_of_false (neg _) (neg _)⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Pulse
