import Rule30.CouplerStripeSelectTrailMeet

/-! At the following tick one copy of the new Q combines with the previous P. The other copy can conditionally fire. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

variable {x : Row} {i : Int} {t n : Nat} {r : Record} {b p q : Bool}

structure Mix (x : Row) (i : Int) (b p q : Bool) : Prop where
  copy : x (i+4)=q
  fire : x (i+5)=(!q && b && !p)
  sum : x (i+6)=(q ^^ !p)
  pair : x (i+7)=(b ^^ !p)

theorem combine {s : Bool} (a : Tail (right x t) i b p) (m : Window (right x t) i q s) :
    Mix (right x (t+1)) i b p s := by
  obtain ⟨_,_,u,v,w⟩ := m
  refine ⟨?_,?_,hold a w,?_⟩
  · rw [advance,show i+4+1=i+5 by omega,show i+4+2=i+6 by omega,u,v,w]
    simp
  · rw [advance,show i+5+1=i+6 by omega,show i+5+2=i+7 by omega,v,w,a.1]
    cases s <;> cases b <;> cases p <;> rfl
  rw [advance,show i+7+1=i+8 by omega,show i+7+2=i+9 by omega,a.1,a.2.1,a.2.2]
  cases b <;> cases p <;> rfl

theorem useBoth (h : Ready (right x t) i n r b)
    (m : Window (right x t) (port i n) p q) :
    Action x t i n r b ∧
    Tail (right x (t+delay n)) i b p ∧
    Mix (right x (t+delay n+1)) i b p (other r b) := by
  have a : Tail (right x (t+delay n)) i b p := by
    rw [Switch.Register.add]
    exact signal h m.1 m.2.1 m.2.2.1
  exact ⟨h.act,a,combine a h.act.memory⟩

theorem previous (h : Ready (right x t) i n r b)
    (m : Window (right x t) (port i n) p q) :
    let u := t+delay n
    right x u (i+8)=(!right x t (port i n+2)) ∧
    (right x (u+1) (i+6) ^^ right x u (i+6))=(!right x t (port i n+2)) := by
  obtain ⟨a,g,f⟩ := useBoth h m
  dsimp only
  rw [g.2.1,f.sum,a.memory.2.2.2.2,m.1]
  cases other r b <;> cases p <;> decide

end Rule30.WriteChain.Select.Trail
