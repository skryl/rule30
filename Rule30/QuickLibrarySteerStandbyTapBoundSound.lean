import Rule30.QuickLibrarySteerStandbyTapBoundTree

namespace Rule30.Quick.Seven.Library.Steer.Standby.Tap.Bound
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

open Tree

def rank : Tree → Row → Int → Nat
  | leaf n,_,_ => n
  | node a b,x,i => if x i then rank b x (i+1) else rank a x (i+1)

theorem depart (a : Tree) (x : Row) (i : Int) :
    rank a x i=rank (next a (x i)) x (i+1) := by
  cases a <;> cases e : x i <;> simp [next,rank,e]

theorem low {a : Tree} (p : positive a=true) (x : Row) (i : Int) : 0<rank a x i := by
  induction a generalizing i with
  | leaf n => simpa [positive,rank] using p
  | node a b ia ib =>
    rw [positive,Bool.and_eq_true] at p
    rw [rank];split
    · exact ib p.2 _
    exact ia p.1 _

theorem high {a : Tree} {n : Nat} (p : below n a=true)
    (x : Row) (i : Int) : rank a x i<n := by
  induction a generalizing i with
  | leaf n => simpa [below,rank] using p
  | node a b ia ib =>
    rw [below,Bool.and_eq_true] at p
    rw [rank];split
    · exact ib p.2 _
    exact ia p.1 _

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

theorem decreases (x : Row) (i : Int) {a b : Tree}
    (e : edge a b (x (i-1)) (x i)=true)
    (p : 0<rank a x (i+1)) (q : rank a x (i+1)<1023) :
    rank b (Rule30.step x) i<rank a x (i+1) := by
  induction a generalizing b i with
  | leaf n =>
    simp only [rank] at p q ⊢
    rw [edge,if_neg (by omega : ¬ (n=0 ∨ n=1023))] at e
    cases h : x i with
    | false => rw [h,if_neg (by decide)] at e;exact high e _ _
    | true =>
      rw [h,if_pos rfl] at e
      rw [depart,show Rule30.step x i= !x (i-1) by
        rw [Rule30.step,h];cases x (i-1) <;> rfl]
      exact high e _ _
  | node a a' ih ih' =>
    rw [edge,Bool.and_eq_true] at e
    cases h : x (i+1) with
    | false =>
      simp only [rank,h,Bool.false_eq_true,if_false] at p q ⊢
      rw [depart]
      apply ih (i+1) _ p q
      rw [Rule30.step,h,show i+1-1=i by omega]
      exact e.1
    | true =>
      simp only [rank,h,if_true] at p q ⊢
      rw [depart]
      apply ih' (i+1) _ p q
      rw [Rule30.step,h,show i+1-1=i by omega]
      exact e.2

theorem drop (x : Row) {a b : Tree} (e : drops a b (x (-1))=true)
    (p : 0<rank a x 0) (q : rank a x 0<1023) :
    rank b (Rule30.step x) 0<rank a x 0 := by
  rw [depart a x] at p q ⊢
  rw [drops,Bool.and_eq_true] at e
  apply decreases x 0 _ p q
  cases x 0
  · exact e.1
  exact e.2

end Rule30.Quick.Seven.Library.Steer.Standby.Tap.Bound
