import Rule30.WatchHeadRefundRun

/-!
The two literal cells Z and A distinguish all three cases. First Z
selects which scratch record changes. When Z was one, A's new value
then distinguishes a unit count from a refund on the second block.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free room)
open HeadRates (shift)
open Ruler (frame)

variable {x : Row} {r n k : Nat} {s : State}

theorem Machine.flag (h : Machine x r n s) :
    x (27+↑r)=decide (u n s=v n s) :=
  h.row.flag.trans h.valid.gap.2

theorem Machine.operation (h : Machine x r n s) :
    if x (27+↑r) then
      u n (turn s)=u n s+fee (free s.slots) ∧ v n (turn s)=v n s ∧
      (turn s).slots=s.slots+2^free s.slots
    else if x (25+↑r) then
      u n (turn s)=u n s ∧ v n (turn s)=v n s+1 ∧ (turn s).slots=s.slots
    else
      u n (turn s)=v n s ∧ v n (turn s)=v n s ∧
      (turn s).slots=s.slots+2-4*(u n s-v n s) := by
  have z := h.row.flag
  rw [shift,State.zero] at z
  rw [z]
  by_cases e : s.gap=0
  · obtain ⟨_,a,_,b,c⟩ := h.valid.issue e
    rw [decide_eq_true e,if_pos rfl]
    exact ⟨b,c,a⟩
  have p : 0<s.gap := by omega
  have l := h.row.left p
  rw [shift] at l
  rw [decide_eq_false e,if_neg (by decide),l]
  have f := (h.valid.finish p).2.2
  have a := h.valid.state.rank.2
  by_cases g : s.gap=1
  · rw [decide_eq_true g,if_pos rfl]
    rw [if_pos g] at f
    rw [g] at a
    refine ⟨f.1,f.2,?_⟩
    rw [turn,if_neg e]
    dsimp only;omega
  rw [decide_eq_false g,if_neg (by decide)]
  rw [if_neg g] at f
  refine ⟨f.1,f.2,?_⟩
  have d := h.valid.gap.1
  rw [scale (by omega : 2≤s.gap)] at a
  rw [turn,if_neg e]
  dsimp only;omega

theorem Machine.update (h : Machine x r n s) (a : room r n s k) :
    let (p,q,w) := decode x k
    let y := run x 46
    let (p',q',w') := decode y (k+46)
    let z := x (27+↑r)
    z=decide (p=q) ∧ y (27+↑r+46)=decide (p'=q') ∧
      (if z then p'=p+fee (free w) ∧ q'=q ∧ w'=w+2^free w
       else if x (25+↑r) then p'=p ∧ q'=q+1 ∧ w'=w
       else p'=q ∧ q'=q ∧ w'=w+2-4*(p-q)) := by
  rw [h.parsed a]
  dsimp only
  rw [h.step.parsed (h.space a)]
  have q := h.step.flag
  rw [Int.natCast_add,←Int.add_assoc] at q
  exact ⟨h.flag,q,h.operation⟩

theorem Machine.changed (h : Machine x r n s) (e : s.gap=0) :
    let j := free s.slots
    let y := shift (run x 46) (↑r+46)
    let z := shift (run x 92) (↑r+92)
    let a := y 25
    a=(!shift x r 25) ∧ a=decide (j=1) ∧ y 26=shift x r 26 ∧
    z 25=a ∧ z 26=(!y 26) ∧
    (if a then u n (turn (turn s))=u n (turn s) ∧
       v n (turn (turn s))=v n (turn s)+1
     else u n (turn (turn s))+fee j=u n (turn s) ∧
       v n (turn (turn s))=v n (turn s)) := by
  obtain ⟨b,c,_,d,z⟩ := h.row.choice e
  have f := HeadSlots.block h.step.row.panel.1
  rw [Int.natCast_add,←HeadEquity.cross] at f
  obtain ⟨_,_,q,g,k⟩ := h.valid.issue e
  have v := h.valid.state.limit
  have l := (h.valid.advance.finish (by omega)).2.2
  rw [q] at l
  have a := h.valid.gap.1
  rw [e,show fee 0=0 by decide] at a
  dsimp only
  change (shift (run x 46) (↑r+↑(46:Nat)) 25=_ ∧ _)
  have w : shift (run x 46) (↑r+46)=frame (shift x r) 46 :=
    (HeadEquity.cross _ _ _).symm
  have o : shift (run x 92) (↑r+92)=frame (frame (shift x r) 46) 46 := by
    rw [←Ruler.add]
    exact (HeadEquity.cross _ _ _).symm
  change shift (run x 46) (↑r+46) 25=_ ∧ _
  rw [w,o,f.left,f.right,z]
  refine ⟨b,d,c,by simp,by simp,?_⟩
  rw [d]
  by_cases eq : free s.slots=1
  · rw [decide_eq_true eq,if_pos rfl]
    rwa [if_pos eq] at l
  rw [decide_eq_false eq,if_neg (by decide)]
  rw [if_neg eq] at l
  exact ⟨by omega,l.2⟩

end Rule30.HeadRefund
