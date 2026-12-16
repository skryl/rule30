import Rule30.WatchHeadCanalTwinNorTagRead

/-! The same station presents a local alarm at +86 exactly when
its incoming pair is 00. The other three cases continue forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
open Rule30.CyclicScan.Twin (Bits)
open Meter.Thirteen
set_option Elab.async false
variable {x : Row} {z : Bits} {k i : Nat}

theorem locked (h : Ready x 0 z) (a : accepts z=false) (l : 48≤i) :
    Locked (run x i) 0 (11+i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r with
  | zero =>
    have c : ∀u v : Bool,accepts (u,v)=false →
        let d := stage (u,v) 48
        11≤d.width ∧ ∀r∈d.free,d.val r%2048∈safe ((11+48)%13) := by decide +kernel
    obtain ⟨g,v,m,p⟩ := frame h (show 48≤horizon z by rw [horizon,a];decide)
    obtain ⟨w,d⟩ := c z.1 z.2 a
    change 11≤(stage z 48).width at w
    refine ⟨g,_,d v m,?_⟩
    intro j hj
    change (_%2^11 : Nat).testBit j=_
    rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    exact p j (by omega)
  | succ j ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact ih.step.2

theorem signal (h : Ready x 0 z) (l : Cycle.date k≤horizon z) :
    run x (Cycle.date k) 2=decide (k=5) := by
  have w : k<6 := by unfold horizon Cycle.date at l;split at l <;> omega
  have c : ∀u v : Bool,∀j : Fin 6,Cycle.date j.val≤horizon (u,v) →
      let d := stage (u,v) (Cycle.date j.val)
      1<d.width ∧ ∀r∈d.free,(d.val r).testBit 1=decide (j.val=5) := by decide +kernel
  obtain ⟨_,v,m,p⟩ := frame h l
  obtain ⟨b,d⟩ := c z.1 z.2 ⟨k,w⟩ l
  exact (p 1 b).symm.trans (d _ m)

theorem live (h : Ready x 0 z) (a : accepts z=false) : Link.Quiet (run x) := by
  have quiet (j : Nat) : Lower (run x j) 0 (11+j) ∧ ¬hit (run x j) 0 := by
    refine ⟨?_,by simpa using h.off a 0 j⟩
    by_cases e : 48≤j
    · exact (locked h a e).1
    exact (frame h (by rw [horizon,a];simp;omega)).1
  have dark (j : Nat) : run x (Cycle.date j) 2=false := by
    by_cases e : 48≤Cycle.date j
    · obtain ⟨_,v,m,p⟩ := locked h a e
      have c : ∀r∈safe 6,r.testBit 1=false := by decide +kernel
      rw [show (11+Cycle.date j)%13=6 by unfold Cycle.date;omega] at m
      exact (p 1 (by decide)).symm.trans (c _ m)
    rw [signal h (by rw [horizon,a];simp;omega)]
    simp only [decide_eq_false_iff_not]
    unfold Cycle.date at e;omega
  exact ⟨fun j => Link.live (fun i _ => quiet i) (dark j),dark,
    fun _ => Cycle.dormant (fun i _ => (quiet i).1 3)⟩

theorem trip (h : Ready x 0 z) (a : accepts z=true) : Link.Report (run x) 5 := by
  obtain ⟨s,q⟩ := h.on a
  refine Link.report s.1 ⟨signal h (by rw [horizon,a];decide),?_⟩
    ⟨q.1,q.now.2⟩ (run_add _ _)
  intro j l
  change run x (Cycle.date j) 2≠true
  rw [signal h (by rw [horizon,a];simp;unfold Cycle.date;omega)]
  simp only [ne_eq,decide_eq_true_eq]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
