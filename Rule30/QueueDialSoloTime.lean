import Rule30.QueueDialSoloOrbit

/-! The original common pulses still arrive. Their complete
ordinary schedule is known independently of the four-cell gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)
open Ruler (frame)

variable (v w : Bits)

theorem bound : Common.start v≤Common.launch w ∧ when v w<Common.cycle := by
  have a := (Common.initial v).1
  have b : 16352≤Common.launch w := by
    rcases w with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> decide +kernel
  have l := Common.bounded w
  unfold when Common.start
  omega

theorem self : when v v=date v := by
  unfold when Common.launch Common.start date
  omega

private theorem narrowed (d : Bool) (t : Nat)
    (h : Common.date d w.b w.c=t%Common.span) :
    filtered w (t%Common.cycle)=true ↔ t%Common.cycle=(shift+Common.launch w)%Common.cycle := by
  let i := (t%Common.cycle)/Common.span
  have l : i<16 := by unfold i Common.cycle Common.span;omega
  have z := calibration.2 w.a w.b w.c d ⟨i,l⟩
  have u : Tall.carry ⟨d,w.b,w.c⟩ i=t%Common.cycle := by
    unfold Tall.carry i
    unfold Common.date at h
    rw [h]
    unfold Common.cycle Common.span
    omega
  change filtered w (Tall.carry ⟨d,w.b,w.c⟩ i)=
    (Tall.carry ⟨d,w.b,w.c⟩ i==(shift+Common.launch w)%Common.cycle) at z
  rw [u] at z
  rw [z,beq_iff_eq]

private theorem stamp (t : Nat) :
    guard (frame (row v) t) w=true ↔
    Common.test (frame Common.core.x (phase v+t)) w.b w.c=true ∧
    filtered w ((phase v+t)%Common.cycle)=true := by
  have z (i : Nat) (h : i<13) : frame (row v) t (5+↑i)=
      Tall.inspect ((phase v+t)%Common.cycle) i := by
    rw [rebase _ _ _ (by omega),show Tall.base+(5+↑i-5)=Tall.base+↑i by omega,
      Tall.lower _ _ h]
  simp only [guard,highGuard,Bool.and_eq_true,filtered,List.all_eq_true,
    List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun i h => (z i h).symm.trans (b i h)⟩
  rintro ⟨a,b⟩
  exact ⟨a,fun i h => (z i h).trans (b i h)⟩

private theorem cancel (a b t : Nat) (l : a≤b) (u : b<Common.cycle) :
    (shift+a+t)%Common.cycle=(shift+b)%Common.cycle ↔ t%Common.cycle=b-a := by
  unfold shift Common.cycle at *
  omega

theorem visitor (t : Nat) :
    guard (frame (row v) t) w=true ↔ t%Common.cycle=when v w := by
  rw [stamp,Common.guardTimes]
  have q : (phase v+t)%Common.cycle=(shift+Common.launch w)%Common.cycle ↔
      t%Common.cycle=when v w :=
    cancel _ _ _ (bound v w).1 (Common.bounded w)
  constructor
  · rintro ⟨h,p⟩
    apply q.mp
    rcases h with e|e
    · exact (narrowed w false _ e).mp p
    exact (narrowed w true _ e).mp p
  intro p
  have a : Common.date w.a w.b w.c=(phase v+t)%Common.span := by
    change Common.launch w%Common.span=(phase v+t)%Common.span
    have e := q.mpr p
    unfold Common.cycle shift at e
    unfold Common.span
    omega
  refine ⟨?_,(narrowed w _ _ a).mpr (q.mpr p)⟩
  cases e : w.a <;> rw [e] at a <;> simp [a]

theorem visitValue (t : Nat) (h : t%Common.cycle=when v w) :
    read (frame (row v) t)=w := by
  rw [onRay]
  apply Common.decoded
  have e := (cancel _ _ t (bound v w).1 (Common.bounded w)).mpr h
  unfold Common.cycle shift at e
  unfold phase Common.span shift
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
