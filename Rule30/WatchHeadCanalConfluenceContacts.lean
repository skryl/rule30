import Rule30.WatchHeadCanalConfluenceProof

/-! At the second record boundary the two actual Queue
contacts reflect both the early intervention and the independent
late interventions. In particular the second contact can depend
on the earlier value of the first one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
open Fast (Top)

theorem atCell (x : Row) (j : Nat) (p : Bool) :
    changeCell x j p ↑j=(x ↑j ^^ p) := by
  cases p <;> simp [changeCell,Flare.Copy.flip]

namespace Trial
variable (c : Trial)

def packed : Nat → Nat
  | 0 => c.seed
  | t+1 => c.next t (packed t)

theorem top (t : Nat) : Top (c.history t) (-10) (c.packed t) := by
  induction t with
  | zero => exact c.beginTop
  | succ t ih => exact c.advance ih

theorem data (t j : Nat) :
    c.history t ↑j=(c.packed t).testBit (j+10) := by
  conv => lhs; rw [show (↑j:Int)= -10+↑(j+10:Nat) by omega]
  exact c.top _ _

def raw := { c with v := false, w := false }

theorem same (t : Nat) (l : t<c.f) : c.history t=c.raw.history t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,history,ih (by omega)]
    simp only [revise,show (t+1==c.f)=false from beq_eq_false_iff_ne.mpr (by omega),
      show c.raw.f=c.f from rfl,show c.raw.e=c.e from rfl]
    rfl

theorem overwrite :
    c.history c.f=changeCell (changeCell (c.raw.history c.f) c.right c.v) c.left c.w := by
  obtain ⟨l,g,_⟩ := c.order
  obtain ⟨t,h⟩ : ∃t,c.f=t+1 := ⟨c.f-1,by omega⟩
  rw [h,history]
  conv => rhs; arg 1; arg 1; rw [history]
  rw [c.same t (by omega)]
  have r : (t+1==c.e)=false := beq_eq_false_iff_ne.mpr (by omega)
  have s : (t+1==c.f)=true := beq_iff_eq.mpr h.symm
  simp only [revise,show c.raw.e=c.e from rfl,show c.raw.f=c.f from rfl,r,s]
  rfl

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem values :
    c.history c.e ↑c.first=(!c.a ^^ c.u) ∧
    c.raw.history c.f ↑c.right=(!c.a ^^ c.u) ∧
    c.raw.history c.f ↑c.left=(!c.b && !(c.a && c.u)) := by
  rw [c.same _ c.order.2.1,data,data,data]
  rcases c with ⟨a,b,u,v,w⟩
  dsimp only [raw,first,right,left,e,f]
  cases a <;> cases b <;> cases u <;> decide +kernel

theorem contacts :
    c.history c.f ↑c.right=c.A ∧ c.history c.f ↑c.left=c.B := by
  have q := c.order.2.2.2.2.2
  obtain ⟨_,a,b⟩ := c.values
  rw [c.overwrite,untouched _ _ _ ↑c.right (by omega),atCell,a,atCell,
    untouched _ _ _ ↑c.left (by omega),b]
  exact ⟨rfl,rfl⟩

theorem earlier :
    c.history c.e=changeCell (run (board c.a c.b) c.e) c.first c.u := by
  have h (t : Nat) (l : t<c.e) : c.history t=run (board c.a c.b) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have g := c.order.2.1
      rw [history,c.idle (by omega) (by omega),ih (by omega),run]
  have l := c.order.1
  obtain ⟨t,q⟩ : ∃t,c.e=t+1 := ⟨c.e-1,by omega⟩
  rw [q,history,revise,if_pos (beq_iff_eq.mpr q.symm),h _ (by omega),run]

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
