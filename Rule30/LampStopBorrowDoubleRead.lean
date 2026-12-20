import Rule30.LampStopBorrowDoubleBoard

/-!
Both outputs are literal. At bit i the first difference appears on
tick 6i+1. Its complement is delivered to the next gate one tick
later. On tick 6i+3 the two successive differences are adjacent.
-/
namespace Rule30.LampStop.Borrow.Double
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {x : Row} {j : Int} {t : Nat} {g h : Bool} {w : List Bool}

theorem Ready.report (a : Ready x j t g h w) (i : Nat) (l : i<w.length) :
    let r := (result g w)[i]'(by simpa)
    let s := (result h (result g w))[i]'(by simpa)
    line x j (t+6*i+1)=((false,r),(true,!r),(r,s)) := by
  induction w generalizing t g h i with
  | nil => simp at l
  | cons q w ih =>
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      exact a.next.1
    | succ i =>
      rw [show t+6*(i+1)+1=t+6+6*i+1 by omega]
      exact ih a.next.2 i (by simpa using l)

theorem Ready.boundary (a : Ready x j t g h w) :
    ∃y,line x j (t+6*w.length)=state (last g w) (last h (result g w)) y := by
  have e : Ready x j t g h (w++[]) := by simpa
  exact (e.more w).2

def Adjacent (x : Row) (j : Int) (g h : Bool) (w : List Bool) :=
  ∀i (l : i<w.length),
    let b := (result g w)[i]'(by simpa)
    let d := (result h (result g w))[i]'(by simpa)
    let k := j-↑(6*i:Nat)
    run x (6*i+1) k=b ∧ run x (6*i+2) (k+1)=(!b) ∧
    run x (6*i+3) (k+1)=b ∧ run x (6*i+3) (k+2)=d

def Flags (x : Row) (j : Int) (g h : Bool) (w : List Bool) :=
  let t := 6*w.length
  run x t (j+1-↑t)=last g w ∧ run x (t+2) (j+3-↑t)=(!last h (result g w))

theorem Ready.read (a : Ready x j 0 g h w) : Adjacent x j g h w := by
  intro i l
  have e := a.report i l
  simp only [Nat.zero_add,line,readAt,Prod.mk.injEq] at e
  dsimp only
  obtain ⟨⟨_,b⟩,⟨_,c⟩,p,q⟩ := e
  exact ⟨by rw [←b];congr 1;omega,by rw [←c];congr 1;omega,
    by rw [←p];congr 1;omega,by rw [←q];congr 1;omega⟩

theorem Ready.flags (a : Ready x j 0 g h w) : Flags x j g h w := by
  obtain ⟨y,z⟩ := a.boundary
  simp only [line,state,readAt,Nat.zero_add,Prod.mk.injEq] at z
  exact ⟨z.1.2,by rw [←z.2.2.2];congr 1;omega⟩

theorem runBoth (j : Int) (x : Row) (g h : Bool) (w : List Bool) :
    Adjacent (load j x g h w) j g h w ∧ Flags (load j x g h w) j g h w :=
  ⟨(loaded j x g h w).read,(loaded j x g h w).flags⟩

theorem twice (g h : Bool) (w : List Bool) :
    number (result h (result g w))+g.toNat+h.toNat=
      number w+2^w.length*((last g w).toNat+(last h (result g w)).toNat) := by
  have a := debit g w
  have b := debit h (result g w)
  rw [result_length] at b
  rw [Nat.mul_add]
  omega

theorem tests (j : Int) (x : Row) (w : List Bool) (p : 0<w.length) :
    let y := load j x true true w
    let t := 6*w.length
    (run y t (j+1-↑t)=true ↔ number w=0) ∧
    (run y (t+2) (j+3-↑t)=false ↔ number w=1) := by
  obtain ⟨a,b⟩ := (runBoth j x true true w).2
  dsimp only
  rw [a,b,underflow,Bool.not_eq_false',underflow]
  have e := debit true w
  have l : 2≤2^w.length := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤w.length from p)
  simp [Bool.toNat] at e
  simp only [true_and]
  constructor
  · intro z
    cases u : last true w <;> simp [u] at e <;> omega
  intro z
  have f : last true w=false := by
    apply Bool.eq_false_iff.mpr
    intro a;have := ((underflow _ _).mp a).2;omega
  rw [f] at e
  simp at e
  omega

end Rule30.LampStop.Borrow.Double
