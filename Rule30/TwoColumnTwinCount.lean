import Rule30.TwoColumnTwinPaths

/-! There are exactly two trials in each later active stage, plus idle. -/
namespace Rule30.Two.Column.Path.Twin
open Reach
open Ray (Table Label State)
open Paths (history)
variable {q : Label 1} {b h : Nat} {w : Paths.Path 1}

private theorem second {r : Label 1} (e : r≠q) : r=other q :=
  (by decide : ∀ a b : Fin 2, a≠b → a=other b) _ _ e

theorem only (g : w∈First.batch q (h+2)) :
    w=xs q (other q) (h+1) ∨ w=ys q (other q) (h+1) := by
  obtain ⟨p,x,y,v⟩ := First.witness g
  obtain ⟨e,a⟩ := (First.verdict_iff _ _ _).mp v
  rw [(First.member g).1] at e a
  obtain ⟨r,t,l⟩ := delayed a
  have ne : r≠q := fun u => a.2 0 (by omega) (show p q=.halt by rw [← u,t])
  rw [second ne] at t l
  change p q=.decX q (other q) ∧ x=h+1 ∨ p q=.decY q (other q) ∧ y=h+1 at l
  rcases l with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact Or.inl (e.trans (runX z t _ _).2)
  exact Or.inr (e.trans (runY z t _ _).2)

theorem include_path {p : Table 1} {s : State 1} (c : covers s b)
    (a : First.atStep p s h) : history p s h∈batch s.pc b h := by
  obtain ⟨g,u⟩ := First.complete _ _ a
  exact List.mem_filter.mpr ⟨g,keep c (Bool.and_eq_true _ _ |>.mp u).2⟩

theorem both (q : Label 1) (v : h+1<b) :
    xs q (other q) (h+1)∈batch q b (h+2) ∧ ys q (other q) (h+1)∈batch q b (h+2) := by
  let p : Table 1 := fun i => if i=q then .decX q (other q) else .halt
  let u : Table 1 := fun i => if i=q then .decY q (other q) else .halt
  have a := runX (p:=p) (q:=q) (r:=other q) (by simp [p]) (by simp [p,different]) (h+1) 0
  have g := runY (p:=u) (q:=q) (r:=other q) (by simp [u]) (by simp [u,different]) 0 (h+1)
  rw [← a.2,← g.2]
  exact ⟨include_path ⟨v,show 0<b by omega⟩ a.1,include_path ⟨show 0<b by omega,v⟩ g.1⟩

theorem two (q : Label 1) (v : h+1<b) : (batch q b (h+2)).length=2 := by
  let a := xs q (other q) (h+1)
  let d := ys q (other q) (h+1)
  have n : [a,d].Nodup := by simp [a,d,xs,ys,List.replicate_succ]
  have r := both q v
  apply Nat.le_antisymm
  · apply Pool.length_le (t:=[a,d]) (distinct _ _ _)
    intro w g
    simpa [a,d] using only (List.mem_filter.mp g).1
  apply Pool.length_le n
  simp [a,d,r]

set_option maxHeartbeats 1000000 in
private theorem small : ∀ (q : Fin 2) (j : Fin 2),
    (First.batch (m:=1) q j.val).length=(if j.val=0 then 1 else 6) ∧
    (batch (m:=1) q 2 j.val).length=(if j.val=0 then 1 else 6) := by
  decide +kernel

theorem early (q : Label 1) (v : 2≤b) (j : Fin 2) :
    (batch q b j.val).length=(if j.val=0 then 1 else 6) := by
  apply Nat.le_antisymm
  · rw [← (small q j).1]
    exact List.length_filter_le _ _
  rw [← (small q j).2]
  apply Pool.length_le (distinct _ _ _)
  intro w g
  obtain ⟨u,a⟩ := List.mem_filter.mp g
  obtain ⟨x,l,y,k,r⟩ := allowed_iff.mp a
  exact List.mem_filter.mpr ⟨u,allowed_iff.mpr ⟨x,by omega,y,by omega,r⟩⟩

theorem total (q : Label 1) (v : 2≤b) (l : h≤b-1) :
    count q b (h+2)=9+3*h := by
  induction h with
  | zero =>
    rw [more,more,show count q b 0=0 by rfl]
    have a : (batch q b 0).length=1 := early q v 0
    have c : (batch q b 1).length=6 := early q v 1
    rw [a,c]
  | succ h ih =>
    rw [more,ih (by omega),two q (by omega)]
    omega

theorem size (q : Label 1) (v : 2≤b) : count q b (b+1)=3*b+6 := by
  have a := total q v (h:=b-1) (by omega)
  rw [show b-1+2=b+1 by omega] at a
  omega

end Rule30.Two.Column.Path.Twin
