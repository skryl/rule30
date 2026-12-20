import Rule30.TrackSpoolQuotientDelayResume

/-!
Changing one generated control bit retimes the following arrivals.
The original fixed detector reacts exactly as if the corresponding
weight had been included or omitted, with no new setup.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open LampStop.Octave
open Meter (detector)

variable {x : Row} {A t r : Nat}

theorem restarted
    (h : Meter.Receiver x (Meter.Fine.port A+↑r) (Meter.Fine.date A-r)
       (Meter.Fine.route A .one) (24+r))
    (a : Bridge.Arrival x (Meter.Fine.port A+↑r) (24+r) .low t)
    (l : r≤Meter.Fine.date A) (c : Nat) (e : r+t=A+3060*c) (s : Nat) :
    detector.fires (run x s) ↔ s+r=Meter.Fine.date A ∧ c=0 := by
  obtain ⟨_,b,d⟩ := Meter.Fine.costs A .one (Tap.value .low)
  have m : Tally.mark .low=500 := rfl
  have k : t+Tally.mark .low+Wander.time (Tap.value .low) (Meter.Fine.route A .one)=
      Meter.Fine.date A-r+3060*c := by rw [b,m];unfold Meter.Fine.date at l ⊢;omega
  by_cases f : c=0
  · rw [f,Nat.mul_zero,Nat.add_zero] at k
    have z : Meter.Fine.port A+↑r-↑(Wander.space (Meter.Fine.route A .one))-675+
        ↑(Meter.Fine.date A-r:Nat)=0 := by have := h.fit;omega
    have w : Meter.Fine.route A .one=Meter.Fine.route A .one++[] :=
      (List.append_nil _).symm
    have y := h.hit a ⟨[],w⟩ k z d
    have g := h.live a w k z
    rw [d] at g
    have p := (Watch.clock a h.cold).2
    rw [k,h.fit] at p
    constructor
    · intro hit
      rcases Nat.lt_trichotomy s (Meter.Fine.date A-r) with u | u | u
      · exact False.elim (y.2 _ u hit)
      · exact ⟨by omega,f⟩
      rw [show s=Meter.Fine.date A-r+(s-(Meter.Fine.date A-r)) by omega,run_add] at hit
      exact False.elim (Meter.quiet g.1 (h.cap p) _ (by omega) hit)
    exact fun m => by rw [show s=Meter.Fine.date A-r by omega];exact y.1
  exact iff_of_false (Meter.Fine.late h a (by omega) s) (fun z => f z.2)

def rival (u v : Code) (k : Nat) (b d : Bool) :=
  let w := u++(k,b)::v
  trial (Meter.Fine.plate (age w) .one) (Meter.Fine.port (age w)) w u d

theorem reroute (u v : Code) (k : Nat) (b d : Bool) (s : Nat) :
    let w := u++(k,b)::v
    detector.fires (run (rival u v k b d) s) ↔
      s+when u=Meter.Fine.date (age w) ∧ sum (u++(k,d)::v)=bound w := by
  let w := u++(k,b)::v
  let x := Meter.Fine.plate (age w) .one
  let j := Meter.Fine.port (age w)
  have a := arrives x j w
  have h : Meter.Fine.Ready (signal x j w) (age w) .one := Meter.Fine.installed (left _ _ _)
  have l : when u≤age w+3060*(bound w-sum w) := by
    have e := timing u v k b b
    dsimp only at e
    unfold w;omega
  have r : when u≤Meter.Fine.date (age w) := by
    have z := (dimensions w).2.2
    unfold Meter.Fine.date Meter.Fine.pad
    omega
  have m := waiting h a l r (preserve x j u v k b d)
  obtain ⟨t,e,c⟩ := effect x j u v k b d
  have y : bound (u++(k,d)::v)=bound w := by
    unfold w;rw [(add u _).2.2.2.1,(add u _).2.2.2.1,bound,bound]
  have f := fit (u++(k,d)::v)
  rw [y] at f
  unfold w at f
  exact (restarted m e r _ c s).trans (and_congr_right fun _ => by omega)

theorem reverse (u v : Code) :
    invert (u++v)=invert u++invert v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨k,b⟩ := a
    rw [List.cons_append,invert,ih,invert,List.cons_append]

def altered (u v : Code) (k : Nat) (b d : Bool) :=
  rival (invert u) (invert v) k (!b) (!d)

theorem reaction (u v : Code) (k : Nat) (b d : Bool) (s : Nat) :
    detector.fires (run (altered u v k b d) s) ↔
      s+when (invert u)=Meter.Fine.date (age (u++(k,b)::v)) ∧ sum (u++(k,d)::v)=0 := by
  have r (a : Bool) : invert u++(k,!a)::invert v=invert (u++(k,a)::v) := by rw [reverse,invert]
  have e : bound (u++(k,d)::v)=bound (u++(k,b)::v) := by
    rw [(add u _).2.2.2.1,(add u _).2.2.2.1,bound,bound]
  have z := (flip (u++(k,d)::v)).2.1
  have z1 := reroute (invert u) (invert v) k (!b) (!d) s
  dsimp only at z1
  rw [altered,z1,r,r,(same _).1,(flip _).1]
  exact and_congr_right fun _ => by omega

end Rule30.TrackSpool.Quotient.Delay
