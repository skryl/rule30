import Rule30.PentaTollEastStrikeGridFifoUniform

/-! The fixed-background installation tolerates arbitrary changes on
the entire initial region from site 8 eastward. This includes patches
extending past the full computation cone. The sentinel of Uniform is
used only for the optional recovery of exact tape multiplicity. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Warm
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

variable {α : Type} {j : Spool.Job α} {x : Row} {k : Nat}

def Matches (j : Spool.Job α) (x : Row) := ∀i,i<8 → x i=j.row i

theorem seed (m : Matches j x) : Held x (j.stock 0) (j.state 0) := by
  constructor
  · exact fun i l => (m i (by omega)).trans (j.seed.base i l)
  exact fun i l => (j.seed.data i l).trans (m _ (by omega)).symm

theorem runs (v : j.Valid) (m : Matches j x) (l : k≤j.size) :
    Held (run x (524288*k)) (j.stock k) (j.state k) := by
  induction k with
  | zero => exact seed m
  | succ k ih =>
    have a := ih (by omega)
    rw [Spool.Job.stock,show j.size-k=j.size-(k+1)+1 by omega,Spool.roll] at a
    rw [Nat.mul_succ,run_add]
    exact (v k l a).1.next

theorem turn (v : j.Valid) (m : Matches j x) (l : k<j.size) :
    Stem.Cycle (run x (524288*k)) (j.stock (k+1)) (j.state (k+1)) (j.report k) ∧
      (j.report k=true → Plate.Ready (run (run x (524288*k)) 69537)) := by
  have a := runs v m (Nat.le_of_lt l)
  rw [Spool.Job.stock,show j.size-k=j.size-(k+1)+1 by omega,Spool.roll] at a
  exact v k l a

theorem done (v : j.Valid) (m : Matches j x) :
    Routing.Op.LeftEq (run x j.date) Anchor.stock := by
  have h := (runs v m (Nat.le_refl _)).base
  rwa [Spool.Job.stock,Nat.sub_self,Spool.roll] at h

theorem sameAlarm (v : j.Valid) (m : Matches j x) (t : Nat) :
    Plate.alarm.fires (run x t) ↔ Plate.alarm.fires (run j.row t) := by
  rw [v.exact]
  constructor
  · intro h
    obtain ⟨k,l,e,b⟩ := Anchor.locate (events:=j.report)
      (fun k l => (turn v m l).1.sparse) (done v m) (Plate.future h)
    exact ⟨k,l,by omega,b⟩
  rintro ⟨k,l,rfl,b⟩
  obtain ⟨w,h⟩ := turn v m l
  rw [run_add]
  apply Plate.fires (h b)
  rw [←run_add]
  exact w.contact.trans b

theorem sameHead (v : j.Valid) (m : Matches j x) (k : Nat) :
    Uniform.read (run x (524288*k))=Uniform.read (j.slot k) := by
  rw [Uniform.read,Uniform.read]
  by_cases l : k≤j.size
  · have a := runs v m l
    have b := v.runs l
    rw [a.base _ (by decide),b.base _ (by decide),
      show (7:Int)=↑(7:Nat) by rfl,Stem.sample a _ (by decide),Stem.sample b _ (by decide)]
  have h := Anchor.high (done v m) (k-j.size)
  rw [←run_add,Spool.Job.date,show 524288*j.size+524288*(k-j.size)=524288*k by omega] at h
  rw [h,v.terminal (by omega),Bool.true_or,Bool.true_or]

variable {w : List Bool}

theorem criterion (h : ∀i,i<8 → x i=Uniform.encoding.row w i) (t : Nat) :
    Plate.alarm.fires (run x t) ↔
      Cyclic.count w w.length=0 ∧ ∃k,w.length≤k ∧ k<(Uniform.job w).size ∧ t=524288*k+69537 := by
  rw [←Uniform.criterion,Uniform.built]
  rw [Uniform.built] at h
  exact sameAlarm (Uniform.valid w) h t

theorem correct (h : ∀i,i<8 → x i=Uniform.encoding.row w i) :
    Halts CTS.next CTS.halted (CTS.initial Tag.program w) ↔ Plate.alarm.eventually x := by
  rw [Uniform.correct,Uniform.built,Detector.eventually,Detector.eventually]
  rw [Uniform.built] at h
  exact exists_congr fun t => (sameAlarm (Uniform.valid w) h t).symm

theorem head (h : ∀i,i<8 → x i=Uniform.encoding.row w i) (l : Cyclic.tape w k≠[]) :
    Uniform.read (run x (524288*k))=(Cyclic.tape w k).headD false := by
  rw [Uniform.built] at h
  rw [sameHead (Uniform.valid w) h,←Uniform.same,Uniform.head _ _ l]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Warm
