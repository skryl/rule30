import Rule30.CouplerNand
import Rule30.QueueVetoAlarm

/-! A Canal pulse fixes the next 35 readings in its own column.
The two preceding clock bits complete a 37-tick word. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
namespace Echo

def word : Nat := 0x36842d6c1

def read (s : Stage) : List Stage → Nat → Bool → Bool
  | _,0,c => decide (40<s.width) && s.free.all fun a => (s.val a).testBit 40==c
  | [],_+1,_ => false
  | a::r,j+1,c => read a r j c

set_option maxRecDepth 8000 in
theorem table : ∀ i : Fin 35,
    read start crossing i.val (word.testBit (2+i.val))=true := by decide +kernel

variable {x : Row} {d : Int} {k p : Nat}

private theorem see {s : Stage} {ds : List Stage} {c : Bool} {j : Nat}
    (h : Lower x (d-41) p) (a : s.holds x (d-41)) (u : check p s ds=true)
    (g : read s ds j c=true) : run x j d=c := by
  induction j generalizing s ds x p with
  | zero =>
    rw [read,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
    obtain ⟨v,f,q⟩ := a
    rw [run,show d=d-41+1+↑(40:Nat) by omega,←q 40 g.1]
    exact beq_iff_eq.mp (g.2 v f)
  | succ j ih =>
    cases ds with
    | nil => simp [read] at g
    | cons z zs =>
      rw [check,Bool.and_eq_true] at u
      rw [read] at g
      obtain ⟨_,l,w⟩ := Stage.advance h a u.1
      rw [show j+1=1+j by omega,run_add]
      exact ih l w u.2 g

theorem packet (h : Pulse x d) (i : Nat) (l : i<35) :
    run x i d=word.testBit (2+i) :=
  see h.1.west h.ready crossed (table ⟨i,l⟩)

theorem mark (h : trace x d p k) (m : Pulse (run x k) d)
    (r : 2≤k) (f : (p+k)%13=11) (j : Nat) (l : j<37) :
    run x (k-2+j) d=word.testBit j := by
  by_cases e : j<2
  · rw [(h.1 _ (by omega)).1.current,clock]
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [show (p+(k-2+0))%13=9 by omega];decide
    rw [show (p+(k-2+1))%13=10 by omega];decide
  rw [show k-2+j=k+(j-2) by omega,run_add,packet m _ (by omega),show 2+(j-2)=j by omega]

end Echo
end Rule30.Coupler
