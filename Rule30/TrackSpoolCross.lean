import Rule30.TrackSpoolParity
import Rule30.RingScan

/-!
Reading a finite number of predecessor rows in the right-moving frame.
The scan below is only a proof device. Its two outputs are a physical
block of an ordinary earlier row and the boundary values for its neighbor.
No exterior condition is used in the local transfer.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open RingScan (Carry)
open RingScan.Carry
set_option Elab.async false
set_option maxHeartbeats 2200000

abbrev Column := List Carry

def raw (x : Row) (t : Nat) (i : Int) := run x t (i+↑t)
def view (x : Row) (t : Nat) (i : Int) : Nat → Word
  | 0 => []
  | n+1 => raw x t i :: view x t (i-1) n

def state (a b : Bool) : Carry := if a then hot else if b then warm else cold

def border (x : Row) (s : Nat) (i : Int) : Nat → Column
  | 0 => []
  | n+1 => state (raw x (s+n) (i+1)) (raw x (s+n) (i+2)) :: border x s i n

def column : Column → Bool → Column × Bool
  | [],b => ([],b)
  | q::cs,b =>
    let u := q.next b
    let r := column cs u.bit
    (u::r.1,r.2)

def cross (q : Column) : Word → Column × Word
  | [] => (q,[])
  | b::bs =>
    let u := column q b
    let r := cross u.1 bs
    (r.1,u.2::r.2)

theorem localCell (a b c : Bool) :
    (state b c).next (localRule a b c)=state a b ∧ (state a b).bit=a := by
  cases a <;> cases b <;> cases c <;> decide

theorem cell (x : Row) (s : Nat) (i : Int) (n : Nat) :
    column (border x s i n) (raw x (s+n) i)=(border x s (i-1) n,raw x s i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : raw x (s+n.succ) i=
        localRule (raw x (s+n) i) (raw x (s+n) (i+1)) (raw x (s+n) (i+2)) := by
      simp only [raw,Nat.add_succ,run,step]
      congr 2 <;> omega
    obtain ⟨p,q⟩ := localCell (raw x (s+n) i) (raw x (s+n) (i+1)) (raw x (s+n) (i+2))
    rw [border,border,a,column]
    simp only [p,q,ih,show i-1+1=i by omega,show i-1+2=i+1 by omega]

theorem block (x : Row) (s : Nat) (i : Int) (n m : Nat) :
    cross (border x s i n) (view x (s+n) i m)=
    (border x s (i-↑m) n,view x s i m) := by
  induction m generalizing i with
  | zero => simp [view,cross]
  | succ m ih =>
    rw [view,view,cross]
    simp only [cell,ih,show i-1-↑m=i-↑(m+1:Nat) by omega]

theorem join (q : Column) (u v : Word) :
    cross q (u++v)=
      ((cross (cross q u).1 v).1,(cross q u).2++(cross (cross q u).1 v).2) := by
  induction u generalizing q with
  | nil => simp [cross]
  | cons a u ih => simp only [List.cons_append,cross,ih]

theorem width (q : Column) (u : Word) : (cross q u).2.length=u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp only [cross,List.length_cons,ih]

theorem collect (x : Row) (s : Nat) (i : Int) (m n : Nat) :
    view x s i (m+n)=view x s i m++view x s (i-↑m) n := by
  induction m generalizing i with
  | zero => simp [view]
  | succ m ih =>
    rw [Nat.succ_add,view,view,ih,show i-1-↑m=i-↑(m+1:Nat) by omega];rfl

theorem look (x : Row) (s : Nat) (i : Int) (m n : Nat) (l : n<m) :
    (view x s i m)[n]?=some (raw x s (i-↑n)) := by
  induction m generalizing n i with
  | zero => omega
  | succ m ih =>
    cases n
    · simp [view]
    rw [view,List.getElem?_cons_succ,ih _ _ (by omega)]
    congr 2 <;> omega

theorem see (x : Row) (s : Nat) (i : Int) (u : Word)
    (h : ∀j<u.length,u[j]?=some (raw x s (i-↑j))) : view x s i u.length=u := by
  induction u generalizing i with
  | nil => rfl
  | cons b bs ih =>
    have l : b=raw x s i := by simpa using h 0 (by simp)
    rw [List.length_cons,view,ih,l]
    intro j v
    have a := h (j+1) (by simpa using v)
    rw [List.getElem?_cons_succ,show i-↑(j+1:Nat)=i-1-↑j by omega] at a
    exact a

end Rule30.TrackSpool.Cross
