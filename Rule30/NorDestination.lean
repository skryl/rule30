import Rule30.NorHandoff

/-!
On the ordinary orbit a computed result changes the destination
of the next update. A single change of either selector output
redirects that update. The second command pair is unchanged by
the earlier test, and the first test needs no changes at the
second stage.
-/
namespace Rule30.NorHandoff
open Counter Pulse Writeback BlockReturn
open NorSweep (Gate)
open NorStream.Section

theorem created (p : Tests) (i : Nat) :
    Gate (prior p i) (addr i+35) true true ∧
    cell (prior p i) 1 (addr i+34) = false := by
  have h := invariant p i
  have pos := position i
  unfold start at pos
  have g : Gate (prior p i) (addr i+35) true true :=
    ⟨(h.at_bit _ 592 (by omega) (by decide)).trans Table.initial.1,
     (h.at_bit _ 593 (by omega) (by decide)).trans Table.initial.2.1,
     (h.at_bit _ 594 (by omega) (by decide)).trans Table.initial.2.2⟩
  refine ⟨g,?_⟩
  rw [show addr i+34=addr i+35-1 by omega,g.result]
  rfl

theorem original (p : Tests) (i : Nat) :
    source p i (addr i+14) = true ∧ source p i (addr i+23) = false ∧
    source p i (addr i+34) = (p i).source := by
  have h := begin_stage p i
  have := position i
  obtain ⟨a,b,c⟩ := Table.original (p i).source
  exact ⟨(h.at_bit _ 574 (by omega) (by decide)).trans a,
    (h.at_bit _ 583 (by omega) (by decide)).trans b,
    (h.at_bit _ 594 (by omega) (by decide)).trans c⟩

/-- Two separate physical commands receive the same bit. Each
command is then used in another NOR. -/
theorem fanout (p : Tests) (i : Nat) :
    Gate (cell (source p i) 12) (addr i+23) (p i).source false ∧
    cell (source p i) 13 (addr i+22) = !(p i).source ∧
    Gate (cell (source p i) 15) (addr i+14) (p i).source false ∧
    cell (source p i) 16 (addr i+13) = !(p i).source := by
  have a := (begin_stage p i).after 12
  have b := (begin_stage p i).after 15
  have := position i
  obtain ⟨x,y,z,q,r,s⟩ := Table.fanout (p i).source
  have f : Gate (cell (source p i) 12) (addr i+23) (p i).source false :=
    ⟨(a.at_bit _ 606 (by omega) (by decide)).trans x,
      (a.at_bit _ 607 (by omega) (by decide)).trans y,
      (a.at_bit _ 608 (by omega) (by decide)).trans z⟩
  have g : Gate (cell (source p i) 15) (addr i+14) (p i).source false :=
    ⟨(b.at_bit _ 603 (by omega) (by decide)).trans q,
      (b.at_bit _ 604 (by omega) (by decide)).trans r,
      (b.at_bit _ 605 (by omega) (by decide)).trans s⟩
  refine ⟨f,?_,g,?_⟩
  · rw [show (13:Nat)=12+1 by decide,step_rows,
      show addr i+22=addr i+23-1 by omega,f.result]
    simp [NorSweep.nor]
  rw [show (16:Nat)=15+1 by decide,step_rows,
    show addr i+13=addr i+14-1 by omega,g.result]
  simp [NorSweep.nor]

/-- The second selector is the actual output of the preceding
gate at +15. Both its destinations still hold 1, independently
of the first selector. -/
theorem handoff (p : Tests) (i : Nat) :
    cell (source p i) 16 (addr i) = true ∧
    cell (source p i) 16 (addr i+4) = true ∧
    cell (source p i) 16 (addr i+13) = !(p i).source := by
  have h := (begin_stage p i).after 16
  have := position i
  obtain ⟨x,y,s⟩ := Table.link_bits (p i).source
  exact ⟨(h.at_bit _ 592 (by omega) (by decide)).trans x,
    (h.at_bit _ 596 (by omega) (by decide)).trans y,
    (h.at_bit _ 605 (by omega) (by decide)).trans s⟩

theorem inputs (p : Tests) (i : Nat) :
    state p i (addr i) = (p i).data.x ∧
    state p i (addr i+4) = (p i).data.y ∧
    state p i (addr i+13) = !(p i).data.sel := by
  have h := next_stage p i
  have := positions i
  obtain ⟨x,y,s⟩ := Table.installed (p i)
  exact ⟨(h.at_bit _ 592 (by omega) (by decide)).trans x,
    (h.at_bit _ 596 (by omega) (by decide)).trans y,
    (h.at_bit _ 605 (by omega) (by decide)).trans s⟩

/-- The second selector is !s. Hence it toggles x if s=0 and
y if s=1. Each of the two new values reaches its own NOR. -/
theorem routed (p : Tests) (i : Nat) :
    Gate (cell (state p i) 16) (addr i+4) (p i).data.high false ∧
    Gate (cell (state p i) 18) (addr i) (p i).data.low false := by
  have a := (next_stage p i).after 16
  have b := (next_stage p i).after 18
  have := positions i
  obtain ⟨x,y,z,q,r,s⟩ := Table.routed (p i)
  exact ⟨⟨(a.at_bit _ 627 (by omega) (by decide)).trans x,
      (a.at_bit _ 628 (by omega) (by decide)).trans y,
      (a.at_bit _ 629 (by omega) (by decide)).trans z⟩,
    ⟨(b.at_bit _ 627 (by omega) (by decide)).trans q,
      (b.at_bit _ 628 (by omega) (by decide)).trans r,
      (b.at_bit _ 629 (by omega) (by decide)).trans s⟩⟩

/-- With an early test there is no further intervention anywhere
along the link. This includes the ordinary s=false run. -/
theorem direct (p : Tests) (i : Nat) (s : Bool)
    (h : p i = ⟨true,⟨true,true,s⟩⟩) :
    state p i = cell (source p i) 16 ∧
    Gate (cell (source p i) 32) (addr i+4) (!s) false ∧
    Gate (cell (source p i) 34) (addr i) s false := by
  have eq : state p i = cell (source p i) 16 := by
    rw [state,h]
    simp [second,Choice.late]
  have g := routed p i
  rw [eq,← step_rows,← step_rows,h] at g
  exact ⟨eq,by simpa [NorRouter.Input.low,NorRouter.Input.high] using g⟩

/-- In one unedited orbit a first NOR supplies 0, both first
commands become 0, and the second selector becomes 1. The
left member of the second 11 pair changes while the right stays high. -/
theorem autonomous (i : Nat) :
    let j := addr i
    let t := start i
    Gate (cell one (before i)) (j+35) true true ∧
    cell one t (j+34) = false ∧
    Gate (cell one (t+12)) (j+23) false false ∧
    Gate (cell one (t+15)) (j+14) false false ∧
    cell one (t+16) (j+13) = true ∧
    cell one (t+16) j = true ∧ cell one (t+16) (j+4) = true ∧
    Gate (cell one (t+32)) (j+4) true false ∧
    Gate (cell one (t+34)) j false false := by
  intro j t
  have a := created natural i
  have b := fanout natural i
  have c := handoff natural i
  have d := (direct natural i false rfl).2
  rw [actual_prior,← step_rows] at a
  simp only [actual_source,← step_rows] at b c d
  exact ⟨a.1,a.2,b.1,b.2.2.1,b.2.2.2,c.1,c.2.1,d⟩

end Rule30.NorHandoff
