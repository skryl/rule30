import Rule30.DoubleTapeRemoteBeatMinimal

/-! The six-bit test can run across the edit with no reset. The five
windows straddling the intervention are exactly the unedited ones. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Pent.Debit (Job)
open Pent.Rewrite.Report renaming duration → ticks

def stream (j : Job) (t : Nat) :=
  if t<j.date then run (row j) t 8 else run (edited j) (t-j.date) 8

def changedAt (j : Job) (t : Nat) :=
  5≤t ∧ ∀ i : Fin 6,stream j (t-5+i.val)=(46:Nat).testBit i.val

theorem remote (j : Job) : 13<pin j := by
  have d := time j
  unfold Pent.Debit.Job.date Pent.Debit.Chunk.delay at d
  unfold pin measured index site Pent.Debit.Chunk.site
  omega

theorem border (j : Job) (t : Nat) (l : t<j.date+5) : stream j t=run (row j) t 8 := by
  rw [stream]
  split
  · rfl
  have e := remote j
  have b : run (row j) t=run (run (row j) j.date) (t-j.date) := by
    rw [←run_add,show j.date+(t-j.date)=t by omega]
  rw [b]
  exact light_cone (fun i _ u => Classical.byContradiction fun z => by
    have := (one j i).mp z
    omega)

theorem crossing (j : Job) (t : Nat) (l : t<j.date+5) : ¬changedAt j t := by
  intro f
  have e := f.1
  have a : six (row j) t := ⟨e,fun i =>
    (border j _ (by omega)).symm.trans (f.2 i)⟩
  apply earlier (terminal j.program 0) (Nat.le_refl _) _ a
  intro _
  unfold date
  rw [time]
  omega

theorem resume (j : Job) (t : Nat) (l : 5≤t) :
    changedAt j (j.date+t) ↔ six (edited j) t := by
  have a (i : Fin 6) :
      stream j (j.date+t-5+i.val)=run (edited j) (t-5+i.val) 8 := by
    rw [stream,if_neg (by omega),show j.date+t-5+i.val-j.date=t-5+i.val by omega]
  simp only [changedAt,six,a,l,show 5≤j.date+t by omega]

theorem continuous (j : Job) (t : Nat) :
    firstAt (changedAt j) t ↔
      t=delay j.program-31 ∧ j.armed=false ∧ Pent.Debit.value j.y=0 := by
  have d : j.date+5≤delay j.program-31 := by
    unfold delay date
    rw [time]
    omega
  by_cases b : t<j.date+5
  · exact iff_of_false (fun a => crossing j t b a.1) (fun a => by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show j.date≤t by omega)
  rw [←flip]
  constructor
  · rintro ⟨g,e⟩
    refine ⟨(resume j v (by omega)).mp g,fun u l a => ?_⟩
    exact e _ (by omega : j.date+u<j.date+v) ((resume j u a.1).mpr a)
  rintro ⟨g,e⟩
  refine ⟨(resume j v (by omega)).mpr g,fun u l a => ?_⟩
  by_cases z : u<j.date+5
  · exact crossing j u z a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show j.date≤u by omega)
  exact e k (by omega) ((resume j k (by omega)).mp a)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
