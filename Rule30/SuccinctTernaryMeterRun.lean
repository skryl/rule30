import Rule30.SuccinctTernaryMeterCycle

/-!
Three independent inputs control two arithmetic records, followed by
two records to restore the trit. A raw cell on the second arithmetic
record marks the first triple intersection at a fixed date. The
pulse count continues to accumulate later intersections.
-/
namespace Rule30.Succinct.Ternary.Meter.Cycle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500
attribute [local irreducible] Rule30.run

variable (u v w : Word) (j : Nat)

def row := machine.explicit.row (code u v w)

theorem installed : row u v w=start (data u v w) := installedRow _ _ _

theorem nonempty :
    Rule30.run (row u v w) (202+137904*(4*j)) (-99-57230*↑(4*j:Nat))=
      decide (0<score u v w j) := by
  rw [installed,report,(entry u v w j).2]

theorem branches :
    let r := row u v w
    let t := 69274+137904*(4*j)
    let i := 98099+195134*(4*j)
    let n := score u v w j
    Rule30.run r (t+2) (↑(t+2:Nat)-↑i)=(decide (n=0) && !(u.bit j || v.bit j)) ∧
    Rule30.run r (t+3) (↑(t+3:Nat)-↑i)=(decide (0<n) || (u.bit j ^^ v.bit j)) ∧
    Rule30.run r (t+4) (↑(t+4:Nat)-↑i)=(decide (n=0) && u.bit j && v.bit j) := by
  rw [installed]
  exact issue u v w j

theorem addressed :
    let s := data u v w
    let q := score u v w j
    let t := 69274+137904*(4*j)+12*q
    let i := 98099+195134*(4*j)
    (∀k<q,gate s (4*j) k 4=false) ∧
    Rule30.run (row u v w) (t+4) (↑(t+4:Nat)-↑i)=(u.bit j && v.bit j) := by
  obtain ⟨h,d⟩ := entry u v w j
  have a := (emit (data u v w) (4*j)).2.2
  rw [h,d,(layout u v w j).1] at a
  have b : ∀x y : Bool,decide (total 0 (triple x y false)%4=2)=(x && y) := by decide +kernel
  rw [installed]
  exact ⟨fun k l => (suppress _ _ k (by rw [d];exact l)).2.2,a.trans (b _ _)⟩

theorem matchBit (a b c : Bool) (n : Nat) :
    decide (n=0 ∧ total (small (a && b)) (triple true true c)%4=0)=
      (decide (n=0) && a && b && c) := by
  cases n <;> cases a <;> cases b <;> cases c <;> rfl

theorem first (hu : j<u.width) (hv : j<v.width) :
    let t := 69276+137904*(4*j+1)
    let i := 98099+195134*(4*j+1)
    Rule30.run (row u v w) t (↑t-↑i)=
      (decide (score u v w j=0) && u.bit j && v.bit j && w.bit j) := by
  have e := (fixed (data u v w) (4*j+1)).1
  obtain ⟨h,_,d,_⟩ := transfer u v w j
  rw [h,d,(layout u v w j).2.1,show norm u j=true from decide_eq_true hu,
    show norm v j=true from decide_eq_true hv,matchBit] at e
  rw [gate,show 69274+137904*(4*j+1)+12*0+2=69276+137904*(4*j+1) by omega] at e
  rw [installed]
  exact e

theorem earlier : score u v w j=0 ↔
    ∀i<j,(u.bit i && v.bit i && w.bit i)=false := by
  induction j with
  | zero => simp [score]
  | succ j ih =>
    rw [score,(show ∀x y : Nat,x+y=0 ↔ x=0 ∧ y=0 by intro x y;omega),ih, Nat.forall_lt_succ_right]
    cases (u.bit j && v.bit j && w.bit j) <;> simp

theorem detection (hu : j<u.width) (hv : j<v.width) :
    let t := 69276+137904*(4*j+1)
    let i := 98099+195134*(4*j+1)
    Rule30.run (row u v w) t (↑t-↑i)=true ↔
      (∀k<j,(u.bit k && v.bit k && w.bit k)=false) ∧
      u.bit j=true ∧ v.bit j=true ∧ w.bit j=true := by
  dsimp only
  rw [first u v w j hu hv]
  simp [earlier,and_assoc]

end Rule30.Succinct.Ternary.Meter.Cycle
