import Rule30.WatchHeadCanalRunwayStrip

/-! Convert either terminal certificate to an every-tick theorem
for the fixed western pair. The station number and the comparison
time are used only in the proof. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway

def Recognized (z k d : Nat) (test : Nat → Nat → Bool) :=
  z%2^(span k)=target%2^(span k) ∧ inspect test d (2+k) (z >>> span k)=true

instance (z k d : Nat) (test : Nat → Nat → Bool) : Decidable (Recognized z k d test) := by
  unfold Recognized
  infer_instance

variable {n k z d t : Nat} {x : Row}

private theorem prelude (w : k≤19) (l : t≤33148)
    (p : run x t=lay (station n k) (2+k) z) (u : Nat) (g : u≤t) :
    ¬Watched.alarm.fires (run x u) := by
  have q : Lower (run x t) (station n k) (2+k) := by rw [p];exact lower _ _ _
  have r := Fork.westward q (19-k)
  rw [show station n k-41*↑(19-k:Nat)=Latch.origin t (33148+n-t) by
    unfold station Latch.origin Latch.distance site;omega,show 2+k+(19-k)=21 by omega] at r
  exact Latch.before (r.phase (by decide)) u g

theorem Reached.report (h : Reached n (run x t) z) (w : k≤19) (l : t≤33148)
    (q : Recognized z k d sends) :
    Watched.Control.First x (t+(d+129*(33172+n-k))) := by
  have p := h.cut w q.1
  obtain ⟨v,s⟩ := signal q.2 (station n k)
  obtain ⟨f,b⟩ := fires (deliver v s (33172+n-k)).1
  refine ⟨by rw [run_add,p];exact f,?_⟩
  intro i e
  by_cases u : i≤t
  · exact prelude w l p _ u
  rw [show i=t+(i-t) by omega,run_add,p]
  exact b _ (by omega)

theorem Reached.reject (h : Reached n (run x t) z) (w : k≤19) (l : t≤33148)
    (q : Recognized z k d sleeps) : ¬Watched.alarm.eventually x := by
  have p := h.cut w q.1
  rintro ⟨i,f⟩
  by_cases u : i≤t
  · exact prelude w l p _ u f
  rw [show i=t+(i-t) by omega,run_add,p] at f
  exact absent (silent q.2 (station n k)) ⟨_,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
