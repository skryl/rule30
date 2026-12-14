import Rule30.QuickTwentyReturn
import Rule30.Plan.Pinned

/-!
The longer pass is both an optional NAND and a reset. It can
start with two zero copies even if the usual third-bit condition
of Ready fails after an intervention.
-/
namespace Rule30.Quick.Twenty
open Decade (packed)
open Pace (Active)

def second (x : Nat) := packed (ground 8) x
def outer : Decade.Schedule := fun t => schedule (8+t)
def high (x t : Nat) := Decade.word x outer t
def renew (x : Nat) := high x 12

theorem high_step (x t : Nat) :
    high x (t+1)=Watched.tick (clock (8+t)) (high x t) := rfl

private abbrev Fixed (x : Nat) := x.testBit 0=false ∧ x.testBit 1=true

theorem nine (x : Nat) : (high x 9).testBit 0=false ∧ (high x 9).testBit 1=true := by
  let y : Row := fun i => if i≤0 then decide (i%2=0) else x.testBit (i-1).toNat
  have pin : Plan.Pinned.Held y 0 := by
    apply Plan.Pinned.pin_of_alternating
    refine ⟨rfl,?_⟩
    intro i l
    simp only [y,if_pos l,if_pos (show i-1≤0 by omega)]
    by_cases h : i%2=0
    · rw [decide_eq_true h,decide_eq_false (show (i-1)%2≠0 by omega)];rfl
    rw [decide_eq_false h,decide_eq_true (show (i-1)%2=0 by omega)];rfl
  have a (t i : Nat) (l : t≤9) :
      (high x t).testBit i=run y t (1+↑i) := by
    induction t generalizing i with
    | zero =>
      change x.testBit i=y (1+↑i)
      simp only [y,if_neg (show ¬(1:Int)+↑i≤0 by omega),show ((1:Int)+↑i-1).toNat=i by omega]
    | succ t ih =>
      rw [high_step,run,step,show (1:Int)+↑i+1=1+↑(i+1:Nat) by omega,←ih _ (by omega),
        ←ih _ (by omega)]
      cases i with
      | zero =>
        rw [Watched.tick_zero,show (1:Int)+↑(0:Nat)-1=0 by decide,pin]
        rw [pulse,decide_eq_true (by omega)]
      | succ i =>
        rw [Watched.tick_next,show (1:Int)+↑(i+1:Nat)-1=1+↑i by omega,←ih _ (by omega)]
  have p := Plan.Pinned.nine pin
  exact ⟨(a 9 0 (by decide)).trans ((congrArg (run y 9) (show (1:Int)+↑(0:Nat)=0+1 by decide)).trans p.1),
    (a 9 1 (by decide)).trans ((congrArg (run y 9) (show (1:Int)+↑(1:Nat)=0+2 by decide)).trans p.2)⟩

private theorem held {x : Nat} (h : Fixed x) : Fixed (Watched.tick true x) := by
  unfold Fixed
  rw [Watched.tick_zero,show 1=0+1 by decide,Watched.tick_next,h.1,h.2]
  simp [localRule]

private theorem eleven (x : Nat) : Fixed (high x 11) := held (held (nine x))

theorem renewed (x : Nat) : Active (renew x) := by
  have s := eleven x
  have a : (renew x).testBit 0=true := by
    rw [renew,show 12=11+1 by decide,high_step,Watched.tick_zero,s.1,s.2];rfl
  have b : (renew x).testBit 1=true := by
    rw [renew,show 12=11+1 by decide,high_step,show 1=0+1 by decide,Watched.tick_next,s.1,s.2]
    simp [localRule]
  exact ⟨⟨b.trans a.symm,by simp [a]⟩,a⟩

theorem shown (x t : Nat) (h : t≤12) :
    run (second x) t=packed (ground (8+t)) (high x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega),←restore (8+t),Decade.one,high_step]
    · rfl
    unfold Decade.Matches
    by_cases e : t=11
    · rw [e,(eleven x).1]
    simp [pulse,show (8+t)%20≠7 by omega,show (8+t)%20≠19 by omega]

theorem reset_all (x : Nat) : run (second x) 12=row (renew x) := by
  rw [shown _ _ (by decide)]
  rfl

private theorem center (x t : Nat) (l : t<12) (b : Bool) :
    (token b).fires (run (second x) t) ↔
      8+t=tag b ∧ (high x t).testBit 0=false := by
  rw [shown _ _ (by omega),match_token]
  have a : ∀ d : Fin 20, ∀ c : Bool,
      (∀ i : Fin 15, ground d.val i.val=ground (tag c) i.val) ↔ d.val=tag c :=
    by decide +kernel
  have e := a ⟨8+t,by omega⟩ b
  dsimp only at e
  simp only [Decade.west,e]
  rfl

def Copies (x : Nat) (v : Bool) := x.testBit 0=v ∧ x.testBit 1=v

variable {x : Nat} {v : Bool}

theorem announcement (a : Copies x v) (t : Nat) (h : t≤13) :
    Report (run (second x) t) ↔ (t=1 ∧ v=true) ∨ t=13 := by
  by_cases e : t<12
  · rw [Report,center _ _ e,center _ _ e]
    have q : (high x 1).testBit 0=(!v) := by
      change (Watched.tick true x).testBit 0=_
      rw [Watched.tick_zero,a.1,a.2]
      simp [localRule]
    unfold tag
    simp only [Bool.true_eq_false,↓reduceIte]
    by_cases f : t=1
    · rw [f,q]; cases v <;> decide
    simp [show 8+t≠1 by omega,show 8+t≠9 by omega,f,show t≠13 by omega]
  rw [show t=12+(t-12) by omega,run_add,reset_all,exact (renewed x)]
  omega

theorem copied (a : Copies x true) : Active x :=
  ⟨⟨a.2.trans a.1.symm,by simp [a.1]⟩,a.1⟩

theorem secondary (a : Copies x true) :
    let z := run (second x) 1
    let r := nand (z 3) (z 4)
    run (second x) 7 2=r ∧ run (second x) 8 1=(!r) ∧ run (second x) 8 2=r := by
  dsimp only
  rw [shown _ 7 (by decide),shown _ 1 (by decide),shown _ 8 (by decide)]
  exact (Decade.claim (copied a).1).2.2.2 a.1

end Rule30.Quick.Twenty
