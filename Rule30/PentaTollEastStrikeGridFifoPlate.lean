import Rule30.PentaTollEastStrikeGridFifoAlarm

/-! One spatial Detector works unchanged on the open and closed
receivers, scheduled admission commands, arbitrary-length input
queues, and immediate-append controls. It fires in the empty slot
at offset 69537 and at no other times. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Plate
open ForwardLoom.B75
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

variable {x y : Row} {i : StrikePort.Digit}

theorem regular (h : Held x (Reference.load y) (Closed.packet i)) :
    Ready (run x 69537) := by
  have a := East.round (direct:=false) (y:=Reference.path (finish y)) (Reference.launch i) h
  exact ⟨Strike.pack Reference.back (finish y),_,a⟩

theorem drain (u : List Bool) (t : Nat) :
    alarm.fires (run (Drain.install.row u) t) ↔
      ∃k,t=524288*k+69537 ∧ queue (Drain.install.row u) k=[] := by
  refine exactTimes (Drain.pulse u) ?_ t
  intro k q
  refine ⟨?_,(Drain.pin u k).mpr q⟩
  rw [run_add]
  let x := Drain.install.row u
  let y := Drain.supply (k+1)
  have a := Drain.runs (Drain.seed u) k
  have h : Held (run x (524288*k)) (Drain.load y) (Bell.packet (held x k)) :=
    ⟨a.base.trans (Drain.controller.assembled program k),a.data⟩
  have b := Drain.read (i:=held x k) (y:=Drain.path (finish y)) h
  exact ⟨Strike.pack Drain.back (finish y),_,b⟩

theorem admission {p : Admission.Program} {n r : Nat} (h : Controller.Repeats p n r)
    (u : List Bool) (t : Nat) :
    let x := (Admission.install p n r).row u
    alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ Admission.word p x k=[] := by
  refine exactTimes (P:=fun k => Admission.word p ((Admission.install p n r).row u) k=[])
    (fun s => Admission.pulse h u s) ?_ t
  intro k q
  constructor
  · rw [run_add]
    let x := (Admission.install p n r).row u
    let y := Admission.supply p (k+1)
    have a := Admission.runs (Admission.seed h u) k
    have d : Held (run x (524288*k)) (Admission.load (p k) y)
        (Bell.packet (Admission.state p x k)) :=
      ⟨a.base.trans (Admission.controller.assembled p k),a.data⟩
    have b := Drain.read (i:=Admission.state p x k) (y:=Admission.path (p k) (finish y)) d
    exact ⟨Strike.pack (Admission.back (p k)) (finish y),_,b⟩
  rw [(Admission.readings h u k).1,(Drain.layout _ false).2.2]
  exact q

theorem reference (b : Bool) (u : List Bool) (t : Nat) :
    alarm.fires (run ((Reference.install b).row u) t) ↔ b=false ∧ ∃n,t=524288*n+593825 := by
  constructor
  · intro g
    obtain ⟨a,n,e⟩ := (Reference.pulse _ _ _).mp (future g)
    exact ⟨a,n,by omega⟩
  rintro ⟨a,n,e⟩
  let k := n+1
  have d : t=524288*k+69537 := by unfold k;omega
  rw [d]
  apply fires
  · rw [run_add]
    have r := Reference.runs (Reference.seed b u) k
    exact regular (i:=Closed.held b k) (y:=Reference.supply (k+1))
      ⟨r.base.trans (Reference.controller.assembled program k),r.data⟩
  rw [←run_add,show 524288*k+69537+19=524288*k+69556 by omega,
    (Reference.readings b u k).1,Reference.state]
  exact ⟨a,by unfold k;omega⟩

theorem stem (p : List Bool) (b : Bool) (u : List Bool) (t : Nat) :
    alarm.fires (run ((Stem.install p b).row u) t) ↔
      ∃k,t=524288*k+69537 ∧ Stem.word p b k=[] := by
  refine exactTimes (Stem.pulse p b u) ?_ t
  intro k q
  constructor
  · rw [run_add]
    have a := Stem.runs (Stem.seed p b u) k
    have v : Held (run ((Stem.install p b).row u) (524288*k))
        (Stem.load (Stem.plan p k) (Stem.supply p (k+1))) (Stem.state p b k) :=
      ⟨a.base.trans (Stem.controller.assembled (Stem.plan p) k),a.data⟩
    have e := (Stem.empty _ _ _).mpr q
    rw [Stem.report,decide_eq_true_eq] at e
    rw [Stem.plan,if_neg (by omega),Stem.load,Stem.state,dif_neg (by omega)] at v
    exact regular v
  rw [run_add]
  exact (Stem.registers p b u k).2.2.mpr q

theorem append (p u : List Bool) (t : Nat) :
    alarm.fires (run ((Append.install p).row u) t) ↔
      ∃k,t=524288*k+69537 ∧ Append.queue p k=[] := by
  refine exactTimes (Append.pulse p u) ?_ t
  intro k q
  have e := (Append.empty _ _).mpr q
  refine ⟨?_,(Append.readings p u k).1.trans e⟩
  rw [run_add]
  have a := Append.runs (Append.seed p u) k
  have v : Held (run ((Append.install p).row u) (524288*k))
      (Append.load (Append.plan p k) (Append.supply p (k+1))) (Append.state p k) :=
    ⟨a.base.trans (Append.controller.assembled (Append.plan p) k),a.data⟩
  rw [Append.report,decide_eq_true_eq] at e
  rw [Append.plan,Stem.plan,if_neg (by omega),Append.load,Append.state,dif_neg (by omega)] at v
  exact regular v

theorem appendTimes (p u : List Bool) (t : Nat) :
    alarm.fires (run ((Append.install p).row u) t) ↔
      p.any id=false ∧ ∃n,t=524288*(p.length+n)+69537 := by
  rw [append]
  simp only [←Append.empty,Append.report,decide_eq_true_eq]
  constructor
  · rintro ⟨k,d,h,l⟩
    exact ⟨h,k-p.length,by omega⟩
  rintro ⟨h,n,d⟩
  exact ⟨p.length+n,by omega,h,by omega⟩

theorem control (m : Nat) (u : List Bool) (t : Nat) :
    let e := Append.family (List.replicate m false)
    (alarm.fires (run (e.row (false::u)) t) ↔ ∃n,t=524288*(m+n)+593825) ∧
    ¬alarm.fires (run (e.row (true::u)) t) := by
  dsimp only
  rw [Append.realized,Append.realized,appendTimes,appendTimes]
  have a : (List.replicate m false).any id=false := by
    rw [List.any_eq_false]
    intro b l
    rw [(List.mem_replicate.mp l).2]
    decide
  simp [a,show ∀n,524288*(m+1+n)+69537=524288*(m+n)+593825 by intro n;omega]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Plate
