import Rule30.PortWriteHistory

/-!
A single left half-row implements a possibly infinite list of blocks.
Its first n sites require at most n instructions. All input words
share it and no interventions are used.
-/
namespace Rule30.PortWrite
open Carrier

def Same (x y : Row) (n : Nat) := ∀ j : Nat, j<n → x (-↑j)=y (-↑j)

variable {x y : Row} {n m : Nat}

theorem Same.farther (h : Same x y n) (q : Commands.Op) :
    Same (PortWrite.past q x) (PortWrite.past q y) (n+1) := by
  have eq (k : Nat) (lt : k<n) :
      Commands.back (fun i => x (-↑i-1)) q k = Commands.back (fun i => y (-↑i-1)) q k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have d := h (k+1) lt
      rw [show -(↑(k+1:Nat):Int) = -↑k-1 by omega] at d
      rw [Commands.back,Commands.back,d,ih (by omega)]
  intro j hj
  simp only [PortWrite.past,Commands.undo,Int.neg_neg,Int.toNat_ofNat]
  cases j with
  | zero => rfl
  | succ j =>
    rw [Commands.back,Commands.back]
    exact congrArg Prod.fst (eq j (by omega))

theorem Same.earlier (h : Same x y (n+1)) (k : Nat) :
    Same (PortWrite.prepare x k) (PortWrite.prepare y k) (n+1+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have u := ih 0 (by omega)
    simp only [Int.natCast_zero,Int.neg_zero] at u
    rw [PortWrite.prepare,PortWrite.prepare,lock,lock,u,←Nat.add_assoc]
    exact ih.farther _


theorem Same.setup (h : Same x y n) (c : Card) : Same (c.setup x) (c.setup y) (n+1) := by
  have stronger : Same (c.setup x) (c.setup y) (n+1+1+c.wait) := by
    apply Same.earlier
    apply Same.farther
    intro j hj
    have pos : c.width>0 := Nat.succ_pos _
    rw [Card.target,Card.target]
    split
    · rw [show -(j:Int)+↑c.width= -↑(j-c.width:Nat) by omega]
      exact h _ (by omega)
    rfl
  exact fun i hi => stronger i (by omega)

abbrev Script := Nat → Card

def fill (p : Script) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | r+1 => (p k).setup (fill p (k+1) r)

def tape (p : Script) (k : Nat) : Row := fun i => fill p k ((-i).toNat+1) i

def start (p : Script) (v : Bits) : Row := load (tape p 0) v

theorem stable (p : Script) (k : Nat) (h : n≤m) : Same (fill p k n) (fill p k m) n := by
  induction n generalizing k m with
  | zero => intro j hj;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [fill,fill]
      exact (ih _ (by omega)).setup _

theorem agrees (p : Script) (k n : Nat) : Same (fill p k n) (tape p k) n := by
  intro j hj
  rw [tape,Int.neg_neg,Int.toNat_ofNat]
  exact (stable p k (show j+1≤n by omega) j (by omega)).symm

theorem supply (p : Script) (k : Nat) :
    Agree 0 (tape p k) ((p k).setup (tape p (k+1))) := by
  intro j hj
  have e := ((agrees p (k+1) (-j).toNat).setup (p k)) (-j).toNat (Nat.lt_succ_self _)
  rw [show -(↑(-j).toNat:Int)=j by omega] at e
  exact e

def date (p : Script) : Nat → Nat
  | 0 => 0
  | k+1 => date p k+(p k).duration

def reach (p : Script) : Nat → Nat
  | 0 => 0
  | k+1 => reach p k+(p k).width

def memory (p : Script) (v : Bits) : Nat → Bits
  | 0 => v
  | k+1 => (p k).update (memory p v k)

theorem orbit (p : Script) (v : Bits) (k : Nat) :
    Agree 0 (move (start p v) (date p k) (reach p k)) (tape p k) ∧
    read (move (start p v) (date p k) (reach p k))=memory p v k := by
  induction k with
  | zero =>
    rw [date,reach,move_zero,start,memory,loaded]
    exact ⟨supplied _ _,rfl⟩
  | succ k ih =>
    let r := move (start p v) (date p k) (reach p k)
    have a : Agree 0 r ((p k).setup (tape p (k+1))) :=
      fun i hi => (ih.1 _ hi).trans (supply _ _ i hi)
    rw [date,reach,← move_add,memory,← ih.2]
    exact ⟨Card.rest a,Card.record a⟩

end Rule30.PortWrite
