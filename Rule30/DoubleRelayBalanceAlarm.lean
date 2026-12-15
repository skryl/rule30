import Rule30.DoubleRelayBalanceSilence

/-!
A stationary exact comparison with no prior or spurious reports.
The fixed marker contact starts the detector. A nonzero register
reports after one more tick per ray up to its first unequal digit.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler

def First (x : Row) (n : Nat) :=
  alarm.fires (run x n) ∧ ∀ t<n, ¬alarm.fires (run x t)

variable {x u v : Row} {i y r k : Nat}

theorem report (a : Stripe u) (d : Rightmost v u 12) : alarm.fires v := by
  intro j
  have h : j.val<5 := j.isLt
  by_cases p : j.val=0
  · have g : v 12=false := by
      apply Bool.eq_false_iff.mpr
      intro f
      apply d.1
      rw [f,a _ (by decide)]
      rfl
    rw [show j=⟨0,by decide⟩ by apply Fin.ext;exact p]
    exact g
  have z : ∀ w : Fin 5, w.val≠0 → ink (alarm.start+w.val)=alarm.pattern.get w := by decide
  rw [d.2 _ (by rw [show alarm.start=12 by rfl];omega),
      a _ (by rw [show alarm.start=12 by rfl];omega)]
  exact z j p

theorem Dock.signal (h : Dock x u 0) (p : Rightmost u basis (loc i)) :
    First x (13+i) := by
  have s := calibrated h.ideal
  have a (t : Nat) (ht : 13≤t) : Stripe (run (Balance.ideal x) t) := by
    rw [show t=13+(t-13) by omega,run_add]
    exact s.many _
  constructor
  · have v := (h.diff p).after (13+i)
    rw [show loc i+↑(13+i:Nat)=12 by unfold loc;omega] at v
    exact report (a (13+i) (by omega)) v
  intro t lt
  by_cases b : t<13
  · exact h.early _ b
  intro f
  have g : run x t 12=false := f ⟨0,by decide⟩
  rw [((h.diff p).after t).2 _ (by unfold loc;omega),a t (by omega) _ (by decide)] at g
  exact Bool.noConfusion g

theorem Dock.equal (h : Dock x (load y) y) :
    ¬alarm.eventually (Contact.place x y) := by
  have a : Dock (run (Contact.place x y) (512*y)) basis 0 := by
    have e := h.arrival
    change Dock _ (remain y y) 0 at e
    rwa [origin] at e
  rintro ⟨t,v⟩
  by_cases p : t<512*y+13
  · exact h.before t p v
  rw [show t=512*y+13+(t-(512*y+13)) by omega,run_add,run_add] at v
  exact ((calibrated a).many _).quiet v

theorem Dock.unequal (h : Dock x (load y) r)
    (d : difference r y=2^i*(2*k+1)) :
    First (Contact.place x r) (512*r+13+clock.tap i) := by
  have a : Dock (run (Contact.place x r) (512*r)) (remain r y) 0 := h.arrival
  obtain ⟨g,b⟩ := a.signal (i:=clock.tap i) (active d)
  rw [Nat.add_assoc]
  constructor
  · rw [run_add];exact g
  intro t lt
  by_cases p : t<512*r
  · exact h.silent _ p
  rw [show t=512*r+(t-512*r) by omega,run_add]
  exact b _ (by omega)

theorem Dock.iff (h : Dock x (load y) r) :
    alarm.eventually (Contact.place x r) ↔ r≠y := by
  constructor
  · intro v e
    subst r
    exact h.equal v
  intro v
  obtain ⟨i,k,d⟩ := Ruler.decompose (difference r y) (by unfold difference;omega)
  exact ⟨_,(h.unequal d).1⟩

theorem timing (d : difference r y=2^i*(2*k+1)) :
    First (seed r y) (512*r+13+clock.tap i) := (setup (loaded y) r).unequal d

theorem compare (r y : Nat) : alarm.eventually (seed r y) ↔ r≠y :=
  (setup (loaded y) r).iff

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
