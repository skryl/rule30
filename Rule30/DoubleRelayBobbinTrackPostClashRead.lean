import Rule30.DoubleRelayBobbinTrackPostClashDrift

/-! Either terminal register violates the four-sample drift
equation in every cycle. This gives a bounded-time witness to
the difference between the old and new installations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open TrackChime.Courier
open TagRelay.Apex
set_option Elab.async false
set_option maxHeartbeats 800000

variable {x y : Row} {E s k : Nat} {b b' u : Bool}

theorem tone (old : Sink.Launch (run x E) 0 b) (j t : Nat) (l : t≤14032) (v : t≠2115) :
    run x (E+482+17036*j+t) (-884)=Fixed.baseline t := by
  have h := Sink.atSensor old j t l
  rw [Fixed.tone,if_neg (by omega),←run_add,show Sink.arrival 0=482 from rfl] at h
  rw [show E+482+17036*j+t=E+(482+17036*j+t) by omega]
  exact h

theorem mismatch (old : Sink.Launch (run x E) 0 b) (j : Nat) :
    ¬drift x (E+482+17036*j+1) := by
  rw [drift,show E+482+17036*j+1+64360+1=E+482+17036*(j+3)+13254 by omega,
    show E+482+17036*j+1+64360=E+482+17036*(j+3)+13253 by omega,
    show E+482+17036*j+1+128720=E+482+17036*(j+7)+9469 by omega,
    tone old _ _ (by decide) (by decide),tone old _ _ (by decide) (by decide),
    tone old _ _ (by decide) (by decide),tone old _ _ (by decide) (by decide)]
  decide +kernel

theorem tight (old : Sink.Launch (run x E) 0 b)
    (g : Mask.Pin (Post.source (run y s) k) (Mask.control k) u b')
    (l : 20002≤k) (lt : E+482≤s) :
    ∃t,t≤s+145760 ∧ run x t (-884) ≠ run y t (-884) := by
  let j := (s-(E+482))/17036+1
  let t := E+482+17036*j+1-s
  have a : t≤17040 := by unfold t j;omega
  have e : E+482+17036*j+1=s+t := by unfold t j;omega
  have z := drifts g l a
  apply Classical.byContradiction
  intro f
  have h (r : Nat) (u : r≤s+145760) : run x r (-884)=run y r (-884) :=
    Classical.byContradiction (fun b => f ⟨r,u,b⟩)
  apply mismatch old j
  rw [e,drift,h _ (by omega),h _ (by omega),h (s+t+64360) (by omega),
    h (s+t+128720) (by omega),show s+t+64360+1=s+(t+64360+1) by omega,
    show s+t+64360=s+(t+64360) by omega,show s+t+128720=s+(t+128720) by omega,
    run_add,run_add y s,run_add y s,run_add y s]
  exact z

theorem early (old : Sink.Launch (run x E) 0 b)
    (g : Mask.Pin (Post.source (run y s) k) (Mask.control k) u b')
    (l : 20002≤k) (lt : E+482≤s) :
    ∃t,t+2000≤s+64360*k ∧ run x t (-884) ≠ run y t (-884) := by
  obtain ⟨t,x,y⟩ := tight old g l lt
  exact ⟨t,by omega,y⟩

theorem change (old : Sink.Launch (run x E) 0 b)
    (g : Mask.Pin (Post.source (run y s) k) (Mask.control k) u b')
    (l : 20002≤k) (lt : E+482≤s) :
    ∃t,t≤s+64360*k ∧ run x t (-884) ≠ run y t (-884) := by
  obtain ⟨t,x,y⟩ := tight old g l lt
  exact ⟨t,by omega,y⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
