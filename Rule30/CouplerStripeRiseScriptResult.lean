import Rule30.CouplerStripeRiseScriptEnd

/-! An arbitrary finite binary list orders two distinct writes
per instruction. After the list, further pairs continue at unbounded
depths. A single initial change instead makes the comparison report
at a chosen later rank, preserving the instructions and their dates. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rounds (bs : List Bool) := 3*bs.length

def Ended (x : Row) (bs : List Bool) (t : Nat) :=
  Program x 0 1 bs t ∧ Follow x (rounds bs) t ∧ Sync (phase bs) (rounds bs) t 0

def Continues (x : Row) (m : Nat) :=
  (∀n,¬Alert x n) ∧ ∀n,m≤n → ∃t,Follow x n t ∧ Block x n t false

variable {x : Row} {bs : List Bool} {t h : Nat} {i : Int}

theorem play (bs : List Bool) (p : Prefix x (phase bs) h)
    (l : rounds bs≤h+1) : ∃t,Ended x bs t := by
  have g : 0+3*bs.length≤h+1 := by simpa [rounds] using l
  obtain ⟨t,_,w,q⟩ := runWord p (by decide) bs g (start bs)
  have y := Program.reached bs w Follow.start
  rw [Nat.zero_add] at q y
  exact ⟨t,w,y,q⟩

theorem full (bs : List Bool) :
    ∃t,Ended (load (phase bs)) bs t ∧ Continues (load (phase bs)) (rounds bs) := by
  obtain ⟨t,e⟩ := play bs (uncut _ (rounds bs)) (by omega)
  refine ⟨_,e,silent _,?_⟩
  intro n v
  have p := uncut (phase bs) (n+2)
  obtain ⟨u,f,q⟩ := padding p e.2.2 e.2.1 v (by omega)
  exact ⟨_,f,block (n:=0) p f.pos (by omega) false q⟩

theorem clipped (e : Ended (load (phase bs)) bs t) (c : rounds bs≤h+1)
    (g : Cap x (phase bs) h i) :
    Ended x bs t ∧ ∀n,Alert x n ↔ n=h+1 := by
  obtain ⟨u,q⟩ := play bs g.initial c
  have d : u=t := by
    have j := q.2.2
    have z := e.2.2
    unfold Sync at j z
    omega
  subst u
  exact ⟨q,stop g q.2.2 q.2.1 c⟩

theorem program (bs : List Bool) (r : Nat) :
    ∃t h i,rounds bs+r≤h ∧ h≤rounds bs+r+1 ∧ Hole h i ∧
      Ended (load (phase bs)) bs t ∧ Continues (load (phase bs)) (rounds bs) ∧
      (∀j,j≠i → flip (phase bs) i j=load (phase bs) j) ∧
      flip (phase bs) i i≠load (phase bs) i ∧
      Cap (flip (phase bs) i) (phase bs) h i ∧
      Cap (trim (phase bs) i) (phase bs) h i ∧
      (∀x,Cap x (phase bs) h i → Ended x bs t ∧ ∀n,Alert x n ↔ n=h+1) := by
  obtain ⟨t,u,v⟩ := full bs
  obtain ⟨j,k⟩ := rank (rounds bs+r)
  have g : ∃h i,rounds bs+r≤h ∧ h≤rounds bs+r+1 ∧ Hole h i := by
    rcases nearby k with h|h <;> exact ⟨_,_,by omega,by omega,h⟩
  obtain ⟨h,i,l,z,f⟩ := g
  exact ⟨_,_,_,l,z,f,u,v,fun j a => by rw [flip,if_neg a],
    (change _ _).bit,flipped _ f,trimmed _ f,fun _ y => clipped u (by omega) y⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
