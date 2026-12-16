import Rule30.MovingReelMarchPackFinite

/-!
An alternating pair of deep returns rotates the two generated
operands. The same high cell of the three-place store selects
one out of eight rounds. The starting pair determines the residue.
-/
namespace Rule30.MovingReel.March.Pack
open Echo (Has)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)

def clock : Plan := fun n=>⟨decide (n%2=1),true,0⟩
def residue (x y : Bool) : Nat := (if x then 0 else 2)+(x ^^ y).toNat

variable (x y : Bool) (n : Nat)

theorem even : clock (2*n)=⟨false,true,0⟩ := by
  rw [clock,decide_eq_false (by omega)]

theorem odd : clock (2*n+1)=⟨true,true,0⟩ := by
  rw [clock,decide_eq_true (by omega)]

theorem rotate :
    pair clock x y (2*(n+1))=(!(pair clock x y (2*n)).2,(pair clock x y (2*n)).1) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,pair,pair,even,odd]
  rcases pair clock x y (2*n) with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem frameTime : elapsed clock (2*n)=52+582*n ∧ shift clock (2*n)=26+287*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,elapsed,elapsed,shift,shift,even,odd,ih.1,ih.2]
    simp [ticks,offset,travel] <;> omega

theorem count :
    (residue (pair clock x y (2*n)).1 (pair clock x y (2*n)).2+n)%4=residue x y := by
  induction n with
  | zero => cases x <;> cases y <;> decide +kernel
  | succ n ih =>
    have e (a b : Bool) : (residue (!b) a+1)%4=residue a b := by
      cases a <;> cases b <;> decide +kernel
    rw [rotate]
    have h := e (pair clock x y (2*n)).1 (pair clock x y (2*n)).2
    dsimp only
    omega

theorem mark {z : Row} {a b c : Bool} (h : Has z (Triple.record a b c)) :
    z 45=true ↔ a=false ∧ b=false ∧ c=false := by
  have f : z 45=(Triple.code a b c).testBit 45 := by
    rw [←show word z 0 50=Triple.code a b c from h,Center.word_bit _ _ (by decide)]
    rfl
  rw [f]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem pulse :
    run (boot clock x y) (215+582*n) (-83-287*(n:Int))=true ↔ n%4=residue x y := by
  have e := recurrence clock (2*n) x y
  have f := (waiting (readyAt clock (2*n) e.1) e.2 (Nat.zero_le _)).2
  have z := mark f
  rw [even,hold,station,frame,loaded,view_run,view_run,view_run,view,view,view,
    ←run_add,←run_add,(frameTime n).1,(frameTime n).2,
    show 52+582*n+(163+26*(2*0))=215+582*n by omega,
    show -(↑(26+287*n:Nat):Int)+(-102+(position (2*0)+45))= -83-287*(n:Int)
      by unfold position;omega] at z
  rw [z,←count x y n]
  rcases pair clock x y (2*n) with ⟨a,b⟩
  cases a <;> cases b <;> simp [residue,Bool.toNat] <;> omega

theorem quiet :
    hold (frame (boot clock x y) clock (2*n+1)) 0 45=false := by
  have e := recurrence clock (2*n+1) x y
  have f := mark (waiting (readyAt clock (2*n+1) e.1) e.2 (Nat.zero_le _)).2
  rw [odd] at f
  simpa using f

set_option exponentiation.threshold 1300 in
theorem background :
    ∃s r : Nat,0<r ∧ s+r≤2^(2*elapsed clock 2) ∧
      ∀a b j,j≤(-1:Int)-edge clock 2-s → boot clock a b (j-r)=boot clock a b j := by
  apply periodic clock 0 2 (by decide)
  funext j
  simp only [skip,clock,Nat.zero_add,show (2+j)%2=j%2 by omega]

end Rule30.MovingReel.March.Pack
