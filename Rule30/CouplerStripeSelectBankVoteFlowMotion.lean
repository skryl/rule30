import Rule30.CouplerStripeSelectBankVoteFlowPath
import Rule30.CouplerStripeSelectBankVoteFlowEdge

/-! The scan consumes unboundedly many successive addresses.
It also moves east in physical coordinates without any bound.
It cannot settle into making one handoff on every tick forever. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

variable {x : Row} {m i j : Int}

theorem forward (x : Row) (i : Int) (t v : Nat) :
    position x i t v≤position x i t (v+1) := by
  rw [localStep]
  split <;> omega

theorem fartherEast (e : Edge x m) (i : Int) (t w : Nat) :
    ∃v : Nat,w≤v ∧ position x i t w<position x i t v := by
  by_cases q : ∃v : Nat,w≤v ∧ position x i t w<position x i t v
  · exact q
  have fixed (d : Nat) : position x i t (w+d)=position x i t w := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have g := forward x i t (w+d)
      rw [←Nat.add_assoc]
      have h : ¬ position x i t w<position x i t (w+d+1) := fun u =>
        q ⟨w+d+1,by omega,u⟩
      omega
  obtain ⟨u,l,b⟩ := guardRises e (position x i t w+1) (t+w)
  have z := fixed (u-(t+w)+1)
  rw [←Nat.add_assoc,localStep,fixed,show t+(w+(u-(t+w)))=u by omega,b,if_pos rfl] at z
  omega

theorem escapes (e : Edge x m) (i : Int) (t r : Nat) :
    ∃v : Nat,i+↑t+↑r≤position x i t v := by
  induction r with
  | zero =>
    refine ⟨0,?_⟩
    simp [position,cursor]
  | succ r ih =>
    obtain ⟨w,u⟩ := ih
    obtain ⟨v,_,z⟩ := fartherEast e i t w
    exact ⟨v,by omega⟩

theorem moreWaits (h : Beacon x j) (l : i+1<j) (e : Edge x m) (t n : Nat) :
    ∃u : Nat,n≤u ∧ 0<pause x j i t u := by
  by_cases q : ∃u : Nat,n≤u ∧ 0<pause x j i t u
  · exact q
  have a (u : Nat) (g : n≤u) : pause x j i t u=0 := by
    by_cases r : pause x j i t u=0
    · exact r
    exact False.elim (q ⟨u,g,by omega⟩)
  have v (d : Nat) : date x j i t (n+d)=date x j i t n+d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [←Nat.add_assoc,nextDate,endAt,a _ (by omega),ih,Nat.add_zero,Nat.add_assoc]
  obtain ⟨b,u,y⟩ := guardRises e (site i n+1+↑(date x j i t n)) (date x j i t n)
  let d := b-date x j i t n
  have g := (immediate (issued h l t (n+d)).toFirst).mp (a _ (by omega))
  rw [v,show date x j i t n+d=b by unfold d;omega,right,
    show site i (n+d)+1+↑b=site i n+1+↑(date x j i t n) by unfold site d;omega,y] at g
  contradiction

end Rule30.WriteChain.Select.Bank.Vote.Flow
