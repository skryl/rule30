import Rule30.QuickLibrarySteerPicketRimCheck

namespace Rule30.Quick.Seven.Library.Steer.Picket.Rim
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

open Tree Scan

private theorem advance_eq {t u : Nat} {i j : Int} (p : t%4=u%4) (q : i%7=j%7)
    (b : Bool) (s : Scan) : advance t i b s=advance u j b s := by
  cases s <;> simp [advance,bg,profile,p,q]

private theorem check_eq {t u : Nat} {i j : Int} (p : t%4=u%4) (q : i%7=j%7)
    (a : Tree) (s : Scan) (l c : Bool) : check t a s i l c=check u a s j l c := by
  induction a generalizing i j s l c with
  | leaf n => rw [check,check,advance_eq p q]
  | node n a b ia ib =>
    have e : (i+1)%7=(j+1)%7 := by omega
    rw [check,check,advance_eq p q,advance_eq p q,ia e,ib e]

theorem complete (t : Nat) (i : Int) : test t i=true := by
  let a : Fin 4 := ⟨t%4,by omega⟩
  let b : Fin 7 := ⟨(i%7).toNat,by omega⟩
  have p : t%4=a.val%4 := by unfold a;dsimp;omega
  have q : i%7=(b.val:Int)%7 := by unfold b;dsimp;omega
  have f : (t+1)%4=(a.val+1)%4 := by omega
  have y : (i-1)%7=((b.val:Int)-1)%7 := by omega
  rw [←certified a b]
  simp only [test]
  rw [check_eq f q,advance_eq f y]
  simp only [bg,profile,p,q,y,show (i-2)%7=((b.val:Int)-2)%7 by omega]

def Safe (t : Nat) (y : Row) (i : Int) (n : Nat) : Scan → Prop
  | found d a => d+rank a y i≤n
  | seek d =>
    ∃j≥i,(∀l,i≤l → l<j → y l=bg t l) ∧ y j≠bg t j ∧
      j-i+d+rank (profile t j) y (j+1)≤(n:Int)

def proper : Scan → Prop
  | seek _ => True
  | found _ a => valid a=true

variable {t n : Nat} {i : Int} {y : Row} {s : Scan}

theorem advance_proper (p : proper s) (t : Nat) (i : Int) (b : Bool) :
    proper (advance t i b s) := by
  cases s with
  | seek d =>
    rw [advance];split
    · exact True.intro
    exact (fitted _ _).1
  | found d a => exact branch p _

theorem close (p : proper s) (e : limit n s=true) : Safe t y i n s := by
  cases s with
  | seek d => contradiction
  | found d a =>
    rw [limit,decide_eq_true_eq] at e
    rw [Safe]
    exact Nat.le_trans (Nat.add_le_add_left (upper p y i) _) e

theorem revertStep (p : Safe t y (i+1) n (advance t i (y i) s)) :
    Safe t y i n s := by
  cases s with
  | found d a =>
    rw [Safe,depart]
    exact p
  | seek d =>
    rw [advance] at p
    rw [Safe]
    split at p
    · rename_i e
      obtain ⟨j,l,q,r,u⟩ := p
      refine ⟨j,by omega,?_,r,by omega⟩
      intro z a b
      by_cases w : z=i
      · rw [w,e]
      exact q z (by omega) b
    rename_i e
    rw [Safe] at p
    exact ⟨i,by omega,fun l h u => by omega,e,by omega⟩

theorem verified (x : Row) (i : Int) {a : Tree} (p : proper s)
    (q : check t a s i (x (i-1)) (x i)=true) :
    Safe t (Rule30.step x) i (rank a x (i+1)+1) s := by
  induction a generalizing s i with
  | leaf n =>
    rw [check] at q
    cases e : x i with
    | false => rw [e,if_neg (by decide)] at q;exact close p q
    | true =>
      rw [e,if_pos rfl] at q
      apply revertStep
      rw [show Rule30.step x i= !x (i-1) by
        rw [Rule30.step,e];cases x (i-1) <;> rfl]
      exact close (advance_proper p _ _ _) q
  | node n a b ia ib =>
    rw [check,Bool.and_eq_true] at q
    apply revertStep
    cases e : x (i+1) with
    | false =>
      simp only [rank,e,Bool.false_eq_true,if_false]
      apply ia (i+1) (advance_proper p _ _ _)
      rw [Rule30.step,e,show i+1-1=i by omega]
      exact q.1
    | true =>
      simp only [rank,e,if_true]
      apply ib (i+1) (advance_proper p _ _ _)
      rw [Rule30.step,e,show i+1-1=i by omega]
      exact q.2

end Rule30.Quick.Seven.Library.Steer.Picket.Rim
