import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShield

/-! A single high in the preceding column destroys any discrepancy
at the next site. March to the first permanently low column using
one full reference period per column. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (Agree ray)

def label (t n : Nat) (w : Nat → Bool) := Carrier.sample seed (phase t n w) (tap n)

def align (t n : Nat) (w : Nat → Bool) (q : Bool) :=
  if label t n w=q then phase t n w else phase t n w+span n

def matchesAt (x : Row) (t p u j : Nat) :=
  Agree j (ray x (t+u)) (ray seed (p+u))

def delay (n : Nat) := waitAt n+period n*(stop n-tap n)

variable {x : Row} {t n p j u : Nat} {w : Nat → Bool} {q : Bool}

theorem start (h : installed x t n w q) : matchesAt x t (align t n w q) 0 (tap n) := by
  have g := enough t n w
  rw [matchesAt,Nat.add_zero,Nat.add_zero,align,label,Carrier.sample_eq]
  intro i l
  by_cases a : i=↑(tap n)
  · subst i
    rw [h.2.1]
    split
    · exact Eq.symm (by assumption)
    rename_i e
    exact ((show ∀r s : Bool,r≠s → s=(!r) by decide) _ _ e).trans
      ((clock defect n).flip _ g).symm
  rw [h.1 i (by omega)]
  split
  · rfl
  exact ((clock defect n).prior.later g _ (by unfold tap at l a;omega)).symm

theorem matchesAt.after (h : matchesAt x t p u j) (v : Nat) (l : u≤v) :
    matchesAt x t p v j := by
  have a := Carrier.Agree.after h (v-u)
  rw [←Carrier.add,←Carrier.add,Nat.add_assoc,Nat.add_assoc p,
    Nat.add_sub_of_le l] at a
  exact a

theorem matchesAt.extend (h : matchesAt x t p u j) (b : ray seed (p+u) j=true) :
    matchesAt x t p (u+1) (j+1) := by
  intro i l
  by_cases g : i=↑(j+1:Nat)
  · subst i
    rw [←Nat.add_assoc,←Nat.add_assoc,Carrier.advance,Carrier.advance,
      show (↑(j+1:Nat):Int)-1=↑j by omega,h _ (by omega),h _ (by omega),b,
      localRule,localRule,Bool.true_or,Bool.true_or]
  exact h.after _ (by omega) i (by omega)

theorem march (h : matchesAt x t p 0 (tap n)) (k : Nat) (l : tap n+k≤stop n) :
    matchesAt x t p (waitAt n+period n*k) (tap n+k) := by
  induction k with
  | zero => exact h.after _ (by omega)
  | succ k ih =>
    have a := ih (by omega)
    have b := (found n).2.2.2 (tap n+k) (by omega) (by omega)
    have c := (found n).2.1
    obtain ⟨r,z,f⟩ := hit (by omega) b (p+(waitAt n+period n*k)) (by omega)
    rw [Nat.add_assoc p] at f
    have q := (a.after (waitAt n+period n*k+r) (by omega)).extend f
    rw [Nat.mul_succ]
    exact q.after _ (by omega)

theorem reached (h : matchesAt x t p 0 (tap n)) (l : delay n≤u) :
    matchesAt x t p u (stop n) := by
  have a := (found n).1
  have g := march h (stop n-tap n) (by omega)
  rw [Nat.add_sub_of_le a] at g
  exact g.after _ l

theorem locked (h : installed x t n w q) (l : delay n≤u) :
    ray x (t+u) (stop n)=false := by
  rw [reached (start h) l _ (by omega)]
  exact guard _ _ (by unfold delay at l;omega)

theorem driven (h : installed x t n w q) (l : delay n≤u) :
    let r := ray x (t+u) (gate n)
    ray x (t+u+1) (gate n)=(r ^^ source seed (align t n w q+u) (gate n)) := by
  dsimp only
  rw [Carrier.advance,show (↑(gate n):Int)-1=↑(stop n) by unfold gate;omega,
    locked h l,reached (start h) l _ (by unfold gate;omega),localRule,Bool.false_or,
    Bool.xor_comm]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
