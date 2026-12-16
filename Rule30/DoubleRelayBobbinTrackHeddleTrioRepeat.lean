import Rule30.DoubleRelayBobbinTrackHeddleTrioControl

/-! From every return, including every generated pair, permanently capture the next branch in the very register that keeps running the program. Markers are read on every tick, including startup. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

/-- Every cycle boundary after the first is a generated pair. The low
cycle receives 01 from its third command. On the high cycle, 1 and 1
are left after consuming the leading zero of the earlier 01. -/
theorem again (h : Safe x b) (n : Nat) :
    let j := 3*n
    let y := run x (11*(n+1))
    [y 2,y 3]=[bitAt x (j+3),bitAt x (j+4)] ∧
    [bitAt x (j+2),y 2,y 3]=written b j ++ written b (j+1) ++ written b (j+2) ∧
    Safe y (y 2) ∧
    (∀t,Hold.hit (sample y) t ↔ y 2=true ∧ t%11=0) := by
  intro j y
  have g : Safe y b := h.cycle (n+1)
  have f := fifo h n
  rw [show 3*(n+1)=j+3 by unfold j;omega] at f
  have a : y 2=bitAt x (j+3) := by
    rw [receive h,show j+3=3*(n+1) by unfold j;omega,(front b (n+1)).1,g.result.1]
  have d : y 3=bitAt x (j+4) := by
    rw [receive h,show j+4=3*(n+1)+1 by unfold j;omega,(front b (n+1)).2.1,g.result.2.1]
  refine ⟨by rw [a,d],by rw [a,d];exact f.symm,?_,?_⟩
  · rw [g.result.1];exact g
  rw [g.result.1];exact g.alarm

theorem capture (h : Safe x false) (n : Nat) :
    let y := run x (11*(n+1))
    let z := flip y 2
    y 2=false ∧ z 2=true ∧ (∀i,i≠2 → z i=y i) ∧
    (∀k,decode (run z (tick k))=some (state true k)) ∧
    (∀j,bitAt z (3*j)≠bitAt y (3*j) ∧ bitAt z (3*j+2)≠bitAt y (3*j+2)) ∧
    (∀t,Hold.hit (Hold.raise x (n+1)) t ↔ 11*(n+1)≤t ∧ t%11=0) := by
  intro y z
  have u : Safe y false := h.cycle _
  have v : Safe z true := change h _
  refine ⟨u.result.1,v.result.1,fun _ l => if_neg l,read v,?_,h.train _⟩
  intro j
  rw [receive u,receive u,receive v,receive v,(front true j).1,(front false j).1,
    (front true j).2.2,(front false j).2.2]
  decide

theorem thirdHead (h : Safe x false) (n : Nat) :
    let y := run x (11*n+6)
    let z := flip y 3
    y 3=true ∧ z 3=false ∧ (∀i,i≠3 → z i=y i) ∧
      (∀t,Hold.hit (sample (run z 5)) t ↔ t%11=0) ∧
      (∀k,decode (run z (5+tick k))=some (state true k)) := by
  rw [run_add]
  intro y z
  have e : y 3=true := (pins (h.cycle n)).2.2.2.2.2.1
  have v : Safe (run z 5) true := feedback (h.cycle n)
  refine ⟨e,by simp [z,flip,e],fun _ l => if_neg l,?_,?_⟩
  · intro t
    simp [v.alarm]
  intro k
  rw [run_add,read v]

theorem board (east : Row) (b : Bool) :
    let x := seed east b
    (∀t q,decode (run x t)=some q ↔ ∃k,t=tick k ∧ q=state b k) ∧
    (∀k,bitAt x k=head b k) ∧
    (∀t,Hold.hit (sample x) t ↔ b=true ∧ t%11=0) :=
  ⟨every (Hold.loaded east b),receive (Hold.loaded east b),(Hold.loaded east b).alarm⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
