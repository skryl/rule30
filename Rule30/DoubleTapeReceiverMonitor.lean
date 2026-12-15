import Rule30.DoubleTapeReceiverContact

/-! The first high on an indefinitely sampled raw bit is equivalent
to the fixed detector firing. Only the installation prefix is needed.
No hypotheses are imposed on any later output or upper input. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
set_option Elab.async false

def sample (x : Row) (d k : Nat) := run x (11*k) (tap d)
def Waiting (x : Row) (d k : Nat) := ∀ i<k, sample x d i=false
def Raised (x : Row) (d k : Nat) := Waiting x d k ∧ sample x d k=true
def dueAt (d k : Nat) := 11*(k+1)+delay d

variable {x : Row} {d k : Nat}

theorem Contact.hold (s : Contact x d) (h : Waiting x d k) : Contact (run x (11*k)) d := by
  induction k with
  | zero => exact s
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun r hr => h r (by omega))).again (h _ (by omega))

theorem Contact.observe (s : Contact x d) (h : Waiting x d k) :
    let z := run x (11*(k+1))
    raw x d k=false ∧ raw x d (k+1)=sample x d k ∧
      z (port d+1)=true ∧ z (port d+2)=sample x d k := by
  have a := s.hold h
  have b := a.write
  rw [←run_add,←Nat.mul_succ] at b
  exact ⟨a.lower.2,b⟩

theorem Contact.before (s : Contact x d) (h : Waiting x d k) : Before x d (k+1) :=
  fun r hr => (s.hold (k:=r) (fun i hi => h _ (by omega))).lower.2

theorem Contact.deliver (s : Contact x d) (h : Raised x d k) :
    Onset x d (k+1) ∧ Guard (run x (11*(k+1))) d := by
  obtain ⟨_,a,b,_⟩ := s.observe h.1
  exact ⟨⟨s.before h.1,a.trans h.2⟩,.inl b⟩

theorem Contact.report (s : Contact x d) (h : Raised x d k) : first x (dueAt d k) :=
  s.lower.1.report (s.deliver h).1 (s.deliver h).2

theorem Contact.silent (s : Contact x d) (h : ∀ k, sample x d k=false) :
    ¬detector.eventually x :=
  s.lower.1.silent (fun k => (s.observe (k:=k) (fun r _ => h r)).1)

theorem raised (h : ∃ k, sample x d k=true) : ∃ k, Raised x d k := by
  obtain ⟨k,e⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j, j<k ∧ sample x d j=true
    · obtain ⟨j,hj,v⟩ := earlier
      exact ih j hj v
    exact ⟨k,fun i hi => Bool.eq_false_iff.mpr (fun v => earlier ⟨i,hi,v⟩),e⟩

theorem Contact.eventually (s : Contact x d) :
    detector.eventually x ↔ ∃ k, sample x d k=true := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro never
    exact s.silent (fun k => Bool.eq_false_iff.mpr (fun v => never ⟨k,v⟩)) hit
  intro hit
  obtain ⟨k,h⟩ := raised hit
  exact ⟨_,(detector.read _).mpr (s.report h).1⟩

theorem Contact.exact (s : Contact x d) (t : Nat) :
    first x t ↔ ∃ k, Raised x d k ∧ t=dueAt d k := by
  constructor
  · intro h
    have e : detector.eventually x := ⟨t,(detector.read _).mpr h.1⟩
    obtain ⟨k,w⟩ := raised (s.eventually.mp e)
    exact ⟨k,w,h.unique (s.report w)⟩
  rintro ⟨k,w,rfl⟩
  exact s.report w

/-- Test the actual input bit with an intervention at any failed
sample, even if infinitely many such samples are available. -/
def press (x : Row) (d : Nat) : Row := fun i => if i=tap d then true else x i

theorem Contact.touch (s : Contact x d) (w : Waiting x d (k+1)) :
    let z := run x (11*k)
    let y := press z d
    z (tap d)=false ∧ y (tap d)=true ∧ (∀ i≠tap d, y i=z i) ∧
    (∀ t<11*k, ¬detector.fires (run x t)) ∧
    raw z d 1=false ∧ raw y d 1=true ∧ first y (11+delay d) := by
  let z := run x (11*k)
  have v := s.hold (k:=k) (fun i hi => w _ (by omega))
  have off : z (tap d)=false := w _ (by omega)
  have on : press z d (tap d)=true := if_pos rfl
  have ready : Contact (press z d) d := by
    refine ⟨?_,fun h => (Bool.false_ne_true (h.symm.trans on)).elim⟩
    intro i hi
    rw [press,if_neg (by unfold tap;omega)]
    exact v.1 i hi
  have h : Raised (press z d) d 0 := ⟨fun i hi => False.elim (Nat.not_lt_zero i hi),on⟩
  have low : raw z d 1=false := by
    have p := v.observe (k:=0) (fun i hi => False.elim (Nat.not_lt_zero _ hi))
    exact p.2.1.trans off
  have high : raw (press z d) d 1=true := (ready.deliver h).1.2
  have report := ready.report h
  rw [show dueAt d 0=11+delay d by unfold dueAt;omega] at report
  exact ⟨off,on,fun _ ne => if_neg ne,
    fun t ht hit => s.lower.1.early (s.before w) t (by omega) ((detector.read _).mp hit),
    low,high,report⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
