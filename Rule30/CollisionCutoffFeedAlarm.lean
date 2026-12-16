import Rule30.CollisionCutoffArrival

/-! The same fixed detector works after an arbitrary finite list
of interventions. All altered operating times are accounted for.
The autonomous alarm is proved separately in CollisionCutoffLace. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Ruler
open HiddenTile (Strip)
set_option maxRecDepth 6000

theorem moves (w : Feed) (t : Nat) (l : delay w≤t) :
    live w (t+1)=Rule30.step (live w t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [live,Nat.add_assoc,after,after,run]

theorem sameClock (w : Feed) (t : Nat) (a : delay w≤t) (b : t≤due (total w))
    (i : Nat) (l : i<2) :
    live w t (port (total w)+↑t+↑i)=run (input (initial w)) t (port (total w)+↑t+↑i) := by
  have orig := protectedPair (timed (initial w)).1 (timed (initial w)).2.1
    (bound (initial w)) t b i l
  change frame (raw (total w) (program (initial w))) t (port (total w)+↑i)=_ at orig
  rw [frame,show port (total w)+↑i+↑t=port (total w)+↑t+↑i by omega] at orig
  have z := (arrives w)
  have p := passage z.1 z.2 (t-delay w)
    (by have := (dt w).1;unfold due at b;omega) (by unfold Index.guards;omega) i l
  have m := (dt w).2.2
  rw [frame,(stage w).2,show port (total w)+↑(delay w)+↑i+↑(t-delay w:Nat)=
        port (total w)+↑t+↑i by omega,clock,show (t-delay w)%12=t%12 by omega] at p
  rw [upper _ _ _ (by omega),input,intact _ _ _ _ (by change port (total w)≤_;omega),←total,orig]
  have r : shadow w t=run (shadow w (delay w)) (t-delay w) := by
    rw [shadow,←after,Nat.add_sub_of_le a]
  rw [r]
  exact p

theorem lower (w : Feed) (t : Nat) (b : t≤due (total w)+1)
    (i : Int) (h : i<port (total w)+↑t) :
    live w t i=run (input (initial w)) t i := by
  induction t generalizing i with
  | zero => exact unchanged _ _ _ (by omega) (by unfold port at h;omega)
  | succ t ih =>
    by_cases a : t+1≤delay w
    · exact unchanged _ _ _ a (by unfold port at h;omega)
    have e (j : Int) (r : j<port (total w)+↑t+2) :
        live w t j=run (input (initial w)) t j := by
      by_cases l : j<port (total w)+↑t
      · exact ih (by omega) j l
      let k := (j-(port (total w)+↑t)).toNat
      have q := sameClock w t (by omega) (by omega) k (by unfold k;omega)
      rwa [show port (total w)+↑t+↑k=j by unfold k;omega] at q
    rw [moves _ _ (by omega),run,Rule30.step,Rule30.step,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem later (w : Feed) (u : Nat) (i : Int) (h : i≤12) :
    live w (due (total w)+1+u) i=decide (i%2=0) := by
  induction u generalizing i with
  | zero =>
    rw [Nat.add_zero,lower _ _ (Nat.le_refl _) _ (by unfold port;omega)]
    exact sealed (timed (initial w)).1 (timed (initial w)).2.1
      (bound (initial w)) 0 i h
  | succ u ih =>
    have l := (dt w).2.1
    rw [←Nat.add_assoc,moves _ _ (by unfold due Index.guards;omega),
      Rule30.step,localRule,ih (i-1) (by omega),ih i h]
    by_cases a : i%2=0
    · rw [decide_eq_true a,decide_eq_false (show (i-1)%2≠0 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false a,decide_eq_true (show (i-1)%2=0 by omega),
      decide_eq_true (show (i+1)%2=0 by omega)]
    rfl

theorem response (w : Feed) (t : Nat) :
    detector.fires (live w t) ↔ t=ring (initial w) ∧ exhausts (fed w) := by
  rw [←date,←empty,←total]
  by_cases a : t<delay w
  · have z := (dt w).2.1
    exact iff_of_false (whileReading w t a) (by unfold due Index.guards;omega)
  rw [fires]
  by_cases b : t≤due (total w)
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    exact ahead w s b
  refine iff_of_false ?_ (by omega)
  intro g
  have p := later w (t-(due (total w)+1)) 12 (by decide)
  rw [show due (total w)+1+(t-(due (total w)+1))=t by omega] at p
  exact Bool.false_ne_true ((g 0 (by decide)).trans p)

end Rule30.Collision.Cutoff.Lace
