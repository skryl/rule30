import Rule30.PentaTollEastStrikeGridFifoEcho

/-! The same one-bit path works for Order, for every Growth program
and for Uniform. The first samples and the fixed spatial plate tolerate
arbitrary initial east data. Late translated samples require the edge. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

abbrev Stops (p : CTS.Program) (w : List Bool) :=
  Halts CTS.next CTS.halted (CTS.initial p w)

theorem orderEnd (w : List Bool) :
    Ended (Order.atlas w) (Order.compile w).length (Stops Order.program w) := by
  refine ⟨Order.valid _,rfl,fun t => ?_⟩
  rw [Stops,Order.halts]
  have a := Order.occurrences w t
  rw [Order.built] at a
  exact a

theorem uniformEnd (w : List Bool) :
    Ended (Uniform.job w) w.length (Cyclic.count w w.length=0) := by
  refine ⟨Uniform.valid _,rfl,fun t => ?_⟩
  have a := Uniform.criterion w t
  rw [Uniform.built] at a
  exact a

theorem programEnd (p : CTS.Program) (w : List Bool)
    (a : Stops p w ↔ Plate.alarm.eventually (Uniform.encoding.row w)) :
    Ended (Uniform.job w) w.length (Stops p w) := by
  refine ⟨Uniform.valid _,rfl,fun t => ?_⟩
  rw [a,Uniform.built,(uniformEnd w).halt]
  exact (uniformEnd w).reports _

theorem order (w : List Bool) (t : Nat) :
    run (Order.encoding.row w) t (site t)=true ↔
      Stops Order.program w ∧ dates (Order.compile w).length t := by
  rw [Order.built]
  exact (orderEnd w).alarms t

theorem growth (a : Growth.Table) (w : List Bool) (t : Nat) :
    run (Uniform.encoding.row w) t (site t)=true ↔
      Stops (Growth.program a) w ∧ dates w.length t := by
  rw [Uniform.built]
  exact (programEnd _ _ (Growth.correct a w)).alarms t

theorem uniform (w : List Bool) (t : Nat) :
    run (Uniform.encoding.row w) t (site t)=true ↔ Stops Tag.program w ∧ dates w.length t := by
  rw [Uniform.built]
  exact (programEnd _ _ (Uniform.correct w)).alarms t

theorem lateOrder (w : List Bool) (cut : Nat) :
    Stops Order.program w ↔ ∃t,cut≤t ∧ run (Order.encoding.row w) t (site t)=true := by
  rw [Order.built]
  exact (orderEnd w).listen cut

theorem lateGrowth (a : Growth.Table) (w : List Bool) (cut : Nat) :
    Stops (Growth.program a) w ↔ ∃t,cut≤t ∧ run (Uniform.encoding.row w) t (site t)=true := by
  rw [Uniform.built]
  exact (programEnd _ _ (Growth.correct a w)).listen cut

theorem lateUniform (w : List Bool) (cut : Nat) :
    Stops Tag.program w ↔ ∃t,cut≤t ∧ run (Uniform.encoding.row w) t (site t)=true := by
  rw [Uniform.built]
  exact (programEnd _ _ (Uniform.correct w)).listen cut

theorem warmOrder {w : List Bool} {x : Row} (h : ∀i,i<8 → x i=Order.encoding.row w i) (t : Nat) :
    original x t ↔ Stops Order.program w ∧ t=tick (Order.compile w).length := by
  rw [Order.built] at h
  exact (orderEnd w).one h t

theorem warmGrowth (a : Growth.Table) {w : List Bool} {x : Row}
    (h : ∀i,i<8 → x i=Uniform.encoding.row w i) (t : Nat) :
    original x t ↔ Stops (Growth.program a) w ∧ t=tick w.length := by
  rw [Uniform.built] at h
  exact (programEnd _ _ (Growth.correct a w)).one h t

theorem finalDate (r : Order.Script) (q : Bool) (d : Nat) :
    Order.Record.date d q r (Order.symbols q r).length=524288*r.length := by
  induction r generalizing q with
  | nil => rfl
  | cons a r ih =>
    rw [Order.symbols,List.length_cons]
    by_cases e : a.face.valid q=true
    · rw [if_pos e,List.length_cons,Order.Record.advance e,ih]
      omega
    rw [if_neg e,Order.Record.idle e,ih]
    omega

theorem strictOrder {w : List Bool} {t : Nat} (a : run (Order.encoding.row w) t (site t)=true) :
    let n := (Order.transcript w).length
    CTS.halted (Order.Record.state w n) ∧ Order.Record.time w n<t ∧
      ∃s,s<t ∧ Plate.alarm.fires (run (Order.encoding.row w) s) := by
  have d := (Order.dead w).mp ((Order.halts w).mp ((order w _).mp a).1)
  rw [Order.built] at a
  have e := (orderEnd w).after a
  dsimp only
  refine ⟨?_,?_,by rw [Order.built];exact e.2⟩
  · change CTS.halted (iterateSource CTS.next (Order.config false w) (Order.transcript w).length)
    rw [(Order.pathToEnd w).time,d]
    rfl
  rw [Order.Record.time,←(Order.compiled w).1,finalDate]
  exact e.1

theorem strictGrowth (a : Growth.Table) {w : List Bool} {t : Nat}
    (h : run (Uniform.encoding.row w) t (site t)=true) :
    Growth.tape a w w.length=[] ∧ 524288*w.length<t ∧
      ∃s,s<t ∧ Plate.alarm.fires (run (Uniform.encoding.row w) s) := by
  obtain ⟨s,g⟩ := (Growth.correct a w).mp ((growth a w t).mp h).1
  refine ⟨((Growth.firstReport a w s).mp g).1,?_⟩
  rw [Uniform.built] at h ⊢
  exact (uniformEnd w).after h

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo
