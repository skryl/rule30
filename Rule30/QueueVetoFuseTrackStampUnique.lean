import Rule30.QueueVetoFuseTrackStampRange
import Rule30.QueueVetoFuseTrackTrial

/-! Distinct genuinely generated probes have distinct elapsed
voltage dates for a fixed program and stride. This concerns
the direct voltage after exactly 2^j further strobes. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Stamp
open Track (machine)
open Queue.Flare.Focus.Path (live)

variable {P u v : Word} {i j : Nat}

theorem separate (a : Genuine P u i) (b : Genuine P v j)
    (f : edge v≤j) (l : u.length<v.length) (h : stamp P u i=stamp P v j) :
    edge u+12≤i := by
  apply Nat.le_of_not_gt
  intro z
  have d := short a z
  have e := lower b (by omega) f
  have g : 2^(20*u.length+11)≤2^(20*v.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem small {k : Nat} (g : Genuine P u i) (l : k≤i) :
    2^(k+1) ∣ 2*value u+5+stamp P u i := by
  rw [aligned g]
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _

theorem compare (a : Genuine P u i) (b : Genuine P v j)
    (e : edge u≤i) (f : edge v≤j)
    (l : u.length≤v.length) (h : stamp P u i=stamp P v j) : u=v := by
  let k := need u.length v.length
  have r : k≤i := by
    rcases Nat.lt_or_eq_of_le l with z|z
    · have d := separate a b f z h
      unfold edge at d;unfold k need
      split <;> first | omega | split <;> omega
    unfold k need;rw [if_pos z.symm];unfold edge at e;omega
  have s : 2^(k+1) ∣ 2*value v+5+stamp P v j := by
    rcases Nat.lt_or_eq_of_le l with z|z
    · have d := generated b f (by omega)
      apply Nat.dvd_trans _ d
      apply Nat.pow_dvd_pow
      unfold k need edge
      split <;> first | omega | split <;> omega
    apply small b
    unfold k need;rw [if_pos z.symm];unfold edge at f;omega
  obtain ⟨p,g⟩ := small a r
  obtain ⟨q,d⟩ := s
  rw [Nat.pow_succ',Nat.mul_assoc] at g d
  apply decode u v l q p
  change value u+2^k*q=value v+2^k*p
  omega

theorem unique (a : Genuine P u i) (b : Genuine P v j) (e : edge u≤i) (f : edge v≤j)
    (h : stamp P u i=stamp P v j) : u=v ∧ i=j := by
  have w : u=v := by
    rcases Nat.le_total u.length v.length with z|z
    · exact compare a b e f z h
    exact (compare b a f e z h.symm).symm
  subst v
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with d|d|d
  · have := strict b d;omega
  · exact d
  have := strict a d;omega

theorem physical (a : Genuine P u i) (b : Genuine P v j) (e : edge u≤i) (f : edge v≤j)
    (h : Span.stride P*stamp P u i=Span.stride P*stamp P v j) :
    u=v ∧ i=j :=
  unique a b e f (Nat.eq_of_mul_eq_mul_left (Span.period P) h)

theorem trialDate (a : Trial) (g : a.Genuine) :
    a.ticks=Span.stride a.P*stamp a.P a.w a.j := by
  change Span.stride a.P*(a.u+2^a.j)=_
  rw [(a.certified.mp g).2];rfl

theorem equalDate (a b : Trial) (p : a.P=b.P)
    (h : a.Genuine) (g : b.Genuine)
    (e : 8*a.w.length≤a.j) (f : 8*b.w.length≤b.j)
    (d : a.ticks=b.ticks) : a.w=b.w ∧ a.j=b.j := by
  rw [trialDate a h,trialDate b g,p] at d
  have s : Genuine a.P a.w a.j := (a.certified.mp h).1
  rw [p] at s
  exact physical s (b.certified.mp g).1 e f d

end Stamp
end Rule30.QueueVeto.FuseTrack
