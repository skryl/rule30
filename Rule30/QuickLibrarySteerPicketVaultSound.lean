import Rule30.QuickLibrarySteerPicketVaultTree

namespace Rule30.Quick.Seven.Library.Steer.Picket.Vault
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

open Tree

def rank : Tree → Row → Int → Nat
  | leaf n,_,_ => n
  | node _ a b,x,i => if x i then rank b x (i+1) else rank a x (i+1)

theorem depart (a : Tree) (x : Row) (i : Int) :
    rank a x i=rank (next a (x i)) x (i+1) := by
  cases a <;> cases e : x i <;> simp [next,rank,e]

theorem walk (m : Nat) (x : Row) (i : Int) {z : Nat}
    (e : Has x i m z) (s : Tree) :
    rank s x i=rank (follow m s z) x (i+m) := by
  induction m generalizing z s i with
  | zero => simp [follow]
  | succ m ih =>
    have p := e 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero] at p
    rw [follow,p,depart,show i+↑(m+1:Nat)=i+1+↑m by omega]
    apply ih
    intro j l
    rw [Nat.testBit_shiftRight,e _ (by omega),show i+↑(1+j:Nat)=i+1+↑j by omega]

theorem upper {a : Tree} (e : valid a=true) (x : Row) (i : Int) :
    rank a x i≤cap a := by
  induction a generalizing i with
  | leaf n => exact Nat.le_refl _
  | node n a b ia ib =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [rank,cap];split
    · exact Nat.le_trans (ib e.2 _) e.1.1.2
    exact Nat.le_trans (ia e.1.2 _) e.1.1.1

theorem branch {a : Tree} (e : valid a=true) (b : Bool) : valid (next a b)=true := by
  cases a with
  | leaf n => rfl
  | node n x y =>
    simp only [valid,Bool.and_eq_true] at e
    cases b
    · exact e.1.2
    exact e.2

theorem marked {a : Tree} {z : Nat} (e : shape z a=true)
    (x : Row) (i : Int) : Mark z (rank a x i) := by
  induction a generalizing i with
  | leaf n => simpa [shape,rank] using e
  | node n a b ia ib =>
    rw [shape,Bool.and_eq_true] at e
    rw [rank];split
    · exact ib e.2 _
    exact ia e.1 _

theorem falls (x : Row) (i : Int) {a b : Tree} {f : Bool}
    (v : valid b=true) (e : check f a b (x (i-1)) (x i)=true)
    (p : f=true → rank a x (i+1)≠1) :
    rank b (Rule30.step x) i < rank a x (i+1)+1-cost f (rank a x (i+1)) := by
  induction a generalizing b i with
  | leaf n =>
    simp only [rank] at p ⊢
    rw [check,if_neg (by exact fun q => p q.1 q.2 : ¬(f=true ∧ n=1))] at e
    rw [decide_eq_true_eq] at e
    cases h : x i with
    | false => rw [h,if_neg (by decide)] at e;exact Nat.lt_of_le_of_lt (upper v _ _) e
    | true =>
      rw [h,if_pos rfl] at e
      rw [depart,show Rule30.step x i= !x (i-1) by
        rw [Rule30.step,h];cases x (i-1) <;> rfl]
      exact Nat.lt_of_le_of_lt (upper (branch v _) _ _) e
  | node m a a' ih ih' =>
    rw [check,Bool.and_eq_true] at e
    cases h : x (i+1) with
    | false =>
      simp only [rank,h,Bool.false_eq_true,if_false] at p ⊢
      rw [depart]
      apply ih (i+1) (branch v _) _ p
      rw [Rule30.step,h,show i+1-1=i by omega]
      exact e.1
    | true =>
      simp only [rank,h,if_true] at p ⊢
      rw [depart]
      apply ih' (i+1) (branch v _) _ p
      rw [Rule30.step,h,show i+1-1=i by omega]
      exact e.2

theorem step (x : Row) {a b : Tree} {f : Bool} (q : x (-1)=f)
    (e : holds a b f=true) (p : f=true → rank a x 0≠1) :
    rank b (Rule30.step x) 0 < rank a x 0+1-cost f (rank a x 0) := by
  rw [depart a x] at p ⊢
  rw [holds,Bool.and_eq_true,Bool.and_eq_true] at e
  apply falls x 0 e.1.1 _ p
  rw [show (0:Int)-1= -1 by decide,q]
  cases x 0
  · exact e.1.2
  exact e.2


end Rule30.Quick.Seven.Library.Steer.Picket.Vault
