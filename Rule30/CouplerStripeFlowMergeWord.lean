import Rule30.CouplerStripeFlowMergeShape

/-! Invert the two ticks after a pulse. The first break from the
new alternating phase has one of the two certified inverse prefixes. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {y z : Row} {a : Int} {t : Nat}

theorem undo (y : Row) (t : Nat) (a : Int) :
    Rule30.run y t (a-1)=(Rule30.run y (t+1) a ^^
      (Rule30.run y t a || Rule30.run y t (a+1))) := by
  rw [Rule30.run,Rule30.step,Rule30.localRule]
  exact (show ∀v w : Bool,v=((v ^^ w) ^^ w) by decide) _ _

theorem Shape.inner (s : Shape y z a t) :
    Rule30.run y (t+1) a=false ∧ Rule30.run y (t+1) (a-1)=true ∧
    Rule30.run y (t+1) (a-2)=true ∧ Rule30.run y (t+1) (a-3)=false ∧
    Rule30.run y (t+1) (a-4)=true := by
  have e : Rule30.run y (t+1) a=false := by
    have u := undo y (t+1) (a+1)
    rw [Int.add_sub_cancel,s.line _ (by omega),s.alt _,s.start,s.guard,
      show a+1+1=a+2 by omega,s.east] at u
    exact u
  have f : Rule30.run y (t+1) (a-1)=true := by
    rw [undo,s.line _ (by omega),s.start,e,s.guard]
    rfl
  have r : z (a-2)=true := by rw [←s.alt.two (a-2),Int.sub_add_cancel,s.start]
  refine ⟨e,f,?_,?_,?_⟩
  · rw [s.mid _ (by omega),r]
  · rw [s.mid _ (by omega),show a-3=a-2-1 by omega,s.alt.left,r];rfl
  rw [s.mid _ (by omega),←s.alt.four (a-4),Int.sub_add_cancel,s.start]

theorem packedGate {v : Row} {a : Int}
    (k : v (a-5)=true) (h : v (a-4)=false) (g : v (a-3)=false)
    (f : v (a-2)=false) (e : v (a-1)=true) (s : v a=true)
    (b : v (a+1)=true) (c : v (a+2)=false) (d : v (a+3)=true)
    (j : v (a+4)=false) : Center.Reverse.word v (a-5) 10=0x171 := by
  have w (i m : Int) (n p : Nat) (r : Bool) (l : i+1=m) (k : v i=r)
      (u : Center.Reverse.word v m n=p) : Center.Reverse.word v i (n+1)=r.toNat+2*p := by
    rw [Center.Reverse.word,k,l,u]
  have v0 : Center.Reverse.word v (a+5) 0=0 := rfl
  have v1 : Center.Reverse.word v (a+4) 1=0 := w _ _ 0 0 false (by omega) j v0
  have v2 : Center.Reverse.word v (a+3) 2=1 := w _ _ 1 0 true (by omega) d v1
  have v3 : Center.Reverse.word v (a+2) 3=2 := w _ _ 2 1 false (by omega) c v2
  have v4 : Center.Reverse.word v (a+1) 4=5 := w _ _ 3 2 true (by omega) b v3
  have v5 : Center.Reverse.word v a 5=11 := w _ _ 4 5 true (by omega) s v4
  have v6 : Center.Reverse.word v (a-1) 6=23 := w _ _ 5 11 true (by omega) e v5
  have v7 : Center.Reverse.word v (a-2) 7=46 := w _ _ 6 23 false (by omega) f v6
  have v8 : Center.Reverse.word v (a-3) 8=92 := w _ _ 7 46 false (by omega) g v7
  have v9 : Center.Reverse.word v (a-4) 9=184 := w _ _ 8 92 false (by omega) h v8
  exact w _ _ 9 184 true (by omega) k v9

theorem Shape.gate (s : Shape y z a t) : Gate (Rule30.run y t) z (a-5) := by
  obtain ⟨v,w,m,n,r⟩ := s.inner
  have e : Rule30.run y t (a-1)=true := by rw [undo,v,s.high];rfl
  have f : Rule30.run y t (a-2)=false := by
    rw [show a-2=a-1-1 by omega,undo,w,e];rfl
  have g : Rule30.run y t (a-3)=false := by
    rw [show a-3=a-2-1 by omega,undo,m,f,show a-2+1=a-1 by omega,e];rfl
  have h : Rule30.run y t (a-4)=false := by
    rw [show a-4=a-3-1 by omega,undo,n,g,show a-3+1=a-2 by omega,f];rfl
  have k : Rule30.run y t (a-5)=true := by
    rw [show a-5=a-4-1 by omega,undo,r,h,show a-4+1=a-3 by omega,g];rfl
  refine ⟨s.alt,?_,fun i l => s.west i (by omega),Or.inr ?_⟩
  · rw [←s.alt.four (a-5),show a-5+4=a-1 by omega,s.alt.left,s.start];rfl
  obtain ⟨b,c,d,j⟩ := s.edge
  exact packedGate k h g f e s.high b c d j

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
