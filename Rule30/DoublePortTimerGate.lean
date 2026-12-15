import Rule30.DoublePortTimer

/-!
Three independent cells meet after an arbitrarily long blank interval.
Changing the single western cell chooses OR or NOR of the eastern
pair. The proof permits arbitrary data outside these three cells
and the intervening blank interval.
-/
namespace Rule30.Double.Depth.Timer

structure Inputs (x : Row) (d : Nat) (g p q : Bool) : Prop where
  west : x (-↑(2*d:Nat))=g
  empty : ∀ i, -(↑(2*d:Nat):Int)<i → i≤↑(2*d:Nat) → x i=false
  first : x (↑(2*d:Nat)+1)=p
  second : x (↑(2*d:Nat)+2)=q

namespace Inputs
variable {x : Row} {d : Nat} {g p q : Bool} (h : Inputs x d g p q)
include h

theorem clear (n : Nat) (i : Int) (l : -(↑(2*d:Nat):Int)+↑n<i)
    (r : i≤↑(2*d:Nat)-↑n) : run x n i=false := by
  have blank (t : Nat) (j : Int) : run (fun _ => false) t j=false := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih => rw [run,step,ih,ih,ih];rfl
  rw [← blank n i]
  exact light_cone (fun k a b => h.empty k (by omega) (by omega))

theorem travel (n : Nat) (a : n≤2*d) :
    run x n (-↑(2*d:Nat)+↑n)=g ∧
    run x n (↑(2*d:Nat)+1-↑n)=p ∧
    run x n (↑(2*d:Nat)+2-↑n)=(if n=0 then q else p || q) := by
  induction n with
  | zero => simpa [run] using And.intro h.west (And.intro h.first h.second)
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih (by omega)
    let i := -(↑(2*d:Nat):Int)+↑n
    let j := (↑(2*d:Nat):Int)+1-↑n
    have left : run x n (i+1)=false := h.clear n _ (by unfold i;omega) (by unfold i;omega)
    have near : run x n (i+2)=false := h.clear n _ (by unfold i;omega) (by unfold i;omega)
    have right : run x n (j-1)=false := h.clear n _ (by unfold j;omega) (by unfold j;omega)
    have far : run x n (j-2)=false := h.clear n _ (by unfold j;omega) (by unfold j;omega)
    rw [show -(↑(2*d:Nat):Int)+↑(n+1:Nat)=i+1 by unfold i;omega,
      show (↑(2*d:Nat):Int)+1-↑(n+1:Nat)=j-1 by unfold j;omega,
      show (↑(2*d:Nat):Int)+2-↑(n+1:Nat)=j by unfold j;omega]
    change run x n i=g at u
    change run x n j=p at v
    rw [show (↑(2*d:Nat):Int)+2-↑n=j+1 by unfold j;omega] at w
    simp only [run,step,localRule,Int.add_sub_cancel,Int.sub_add_cancel,
      show j-1-1=j-2 by omega,show i+1+1=i+2 by omega,u,v,w,left,near,right,far]
    cases p <;> simp

theorem collision (a : 0<d) :
    run x (2*d) 0=g ∧ run x (2*d) 1=p ∧ run x (2*d) 2=(p || q) ∧
    run x (2*d+1) 1=(g ^^ (p || q)) := by
  obtain ⟨u,v,w⟩ := h.travel (2*d) (Nat.le_refl _)
  rw [show -(↑(2*d:Nat):Int)+↑(2*d:Nat)=0 by omega] at u
  rw [show (↑(2*d:Nat):Int)+1-↑(2*d:Nat)=1 by omega] at v
  rw [show (↑(2*d:Nat):Int)+2-↑(2*d:Nat)=2 by omega,if_neg (by omega)] at w
  refine ⟨u,v,w,?_⟩
  change (run x (2*d) 0 ^^ (run x (2*d) 1 || run x (2*d) 2))=_
  rw [u,v,w]
  cases p <;> rfl

end Inputs
end Rule30.Double.Depth.Timer
