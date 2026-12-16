import Rule30.CompassQueueFlareForkTap

/-! Optional switches at exactly the two generated highs. They
remain outside the advancing steering strip on all eight histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
open Quick.Seven.Library.Steer (Present)
set_option Elab.async false

def change (p q : Bool) (t : Nat) : Option Nat :=
  if p && t==136 then some 202 else if q && t==664 then some 726 else none

def applyAt (x : Row) : Option Nat → Row
  | some j => Copy.flip x ↑j
  | none => x

def history (b p q : Bool) : Nat → Row
  | 0 => board b
  | t+1 => applyAt (Rule30.step (history b p q t)) (change p q (t+1))

variable (b p q : Bool)

theorem original : history b false false=run (board b) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [history,ih];rfl

theorem firstEdit (t : Nat) (l : t<136) : history b p q t=run (board b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,ih (by omega),show change p q (t+1)=none by
      simp [change,show t≠135 by omega,show t≠663 by omega]]
    rfl

theorem raised : history b p q 136=applyAt (run (board b) 136) (if p then some 202 else none) := by
  rw [show 136=135+1 by decide,history,firstEdit _ _ _ _ (by decide)]
  cases p <;> cases q <;> rfl

theorem onwards (t : Nat) :
    history b p false (136+t)=run (history b p false 136) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,history,ih,show change p false (136+t+1)=none by
      simp [change,show 136+t≠135 by omega]]
    rfl

theorem restored :
    history b p true 664=Copy.flip (history b p false 664) 726 := by
  have h (t : Nat) (l : t<664) : history b p true t=history b p false t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [history,history,ih (by omega)]
      simp [change,show t≠663 by omega]
  rw [show 664=663+1 by decide,history,h _ (by decide)]
  conv => rhs;rw [history]
  rw [show change p true (663+1)=some 726 by cases p <;> rfl,show change p false (663+1)=none by cases p <;> rfl]
  rfl

private theorem advance (t : Nat) (i : Int) (h : i<↑(t/11:Nat)+44) :
    history b p q (t+1) i=Rule30.step (history b p q t) i := by
  rw [history,change]
  split
  · rename_i e
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    rw [applyAt,Copy.flip,if_neg (by omega)]
  split
  · rename_i e
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    rw [applyAt,Copy.flip,if_neg (by omega)]
  rfl

private theorem block (k r : Nat) (l : r≤11) (i : Int) (g : i+↑r<↑k+44) :
    history b p q (11*k+r) i=run (history b p q (11*k)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [←Nat.add_assoc,advance _ _ _ _ _ (by omega),run,Rule30.step,Rule30.step]
    rw [ih (by omega) _ (by omega),ih (by omega) i (by omega),ih (by omega) _ (by omega)]

private theorem front (k : Nat) : Present (history b p q (11*k)) ↑k true := by
  induction k with
  | zero => exact Retry.Anchor.prepared _
  | succ k ih =>
    have g : Present (run (history b p q (11*k)) 11) (↑k+1) true := ih.next
    rw [Nat.mul_succ,Int.natCast_succ]
    constructor
    · intro i l
      rw [block _ _ _ _ _ (by decide) _ (by omega)]
      exact g.below _ l
    intro i l
    change i<32 at l
    rw [block _ _ _ _ _ (by decide) _ (by omega)]
    exact g.window i l

theorem wind (t : Nat) : Retry.Anchor.Wind (history b p q t) t := by
  obtain ⟨k,r,l,rfl⟩ : ∃k r,r<11 ∧ t=11*k+r := ⟨t/11,t%11,by omega,by omega⟩
  have h := Retry.Anchor.field (front b p q k) l
  constructor
  · rw [block _ _ _ _ _ (by omega) _ (by omega)]
    exact h.1
  intro i hi
  rw [block _ _ _ _ _ (by omega) _ (by omega)]
  exact h.2 i hi

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
