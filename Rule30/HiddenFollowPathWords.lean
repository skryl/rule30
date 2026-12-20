import Rule30.HiddenFollowPathStation

/-!
Two-level addressing with independently installed records. A row of m
pairs steers a read inside its local array of m+1 bits. A complementary
row after that array refunds the time difference, so looking through
an arbitrary number of other records does not bias the selection.
-/
namespace Rule30.HiddenFollow.Phase.Path
open State (low)
open Tally (mark)

def term (front a b : Bool) :=
  if front then [a,!a,true,!b,b,false,false] else record a b

def repeatWord (v : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => v++repeatWord v n

def aligner (f : Bool) := if f then [true,false,false] else [false,false]

def side (f : Bool) : List (Bool × Bool) → List Bool
  | [] => []
  | (a,b)::v => repeatWord (term f a b) 59 ++ (aligner f ++ side f v)

def start (d : Bool) := [!d,d,true]
def literal (d : Bool) := start d ++ [true,false,true,false,false]

def bank : List Bool → List Bool
  | [] => []
  | d::v => literal d ++ bank v

structure Block (m : Nat) where
  inputs : List (Bool × Bool)
  cells : List Bool
  rows : inputs.length=m
  columns : cells.length=m+1

def Block.body {m : Nat} (b : Block m) :=
  side true b.inputs ++ bank b.cells ++ side false b.inputs ++ record false false

def width (m : Nat) := 759960*m+13860
def ticks (m : Nat) := 573300*m+10460
def count (m : Nat) := 780*m+14
def stride (m : Nat) := 549*m+10

theorem repeated (v : List Bool) (h : finish low v=low) (n : Nat) :
    distance (repeatWord v n)=n*distance v ∧ (repeatWord v n).length=n*v.length ∧
    finish low (repeatWord v n)=low ∧ elapsed low (repeatWord v n)=n*elapsed low v := by
  induction n with
  | zero => simp [repeatWord,distance,finish,elapsed]
  | succ n ih =>
    rw [repeatWord,distance_append,List.length_append,finish_append,elapsed_append,h,
      ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ⟨Nat.add_comm _ _,Nat.add_comm _ _,rfl,Nat.add_comm _ _⟩

theorem costs (f a b : Bool) :
    distance (term f a b)= (if f then 6930 else 5736) ∧ (term f a b).length=(if f then 7 else 6) ∧
    finish low (term f a b)=low ∧
    (if f then elapsed low (term f a b)=5213+34*(a && b).toNat
      else elapsed low (term f a b)+34*(a && b).toNat=4342) := by
  cases f <;> cases a <;> cases b <;> decide +kernel

theorem amount (f : Bool) (v : List (Bool × Bool)) :
    distance (side f v)= (if f then 411738 else 340098)*v.length ∧
    (side f v).length=(if f then 416 else 356)*v.length ∧
    finish low (side f v)=low ∧
    (if f then elapsed low (side f v)=309738*v.length+2006*dot v
      else elapsed low (side f v)+2006*dot v=257444*v.length) := by
  induction v with
  | nil => cases f <;> decide +kernel
  | cons z v ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨d,l,g,h⟩ := costs f a b
    obtain ⟨w,k,e,r⟩ := repeated _ g 59
    rw [d] at w
    rw [l] at k
    have base : distance (aligner f)=(if f then 2868 else 1674) ∧
        (aligner f).length=(if f then 3 else 2) ∧ finish low (aligner f)=low ∧
        elapsed low (aligner f)=(if f then 2171 else 1266) := by cases f <;> decide
    simp only [side,distance_append,List.length_append,finish_append,elapsed_append,w,k,e,r,
      base.1,base.2.1,base.2.2.1,base.2.2.2,ih.1,ih.2.1,ih.2.2.1,List.length_cons,dot,
      List.length_nil]
    have u := ih.2.2.2
    cases f <;> simp only [if_true,Bool.false_eq_true,if_false] at h u w k ⊢ <;> exact ⟨by omega, by omega, trivial, by omega⟩

theorem one_cell (d : Bool) : distance (literal d)=8124 ∧ (literal d).length=8 ∧
    finish low (literal d)=low ∧ elapsed low (literal d)=6118 := by
  cases d <;> decide +kernel

theorem table (v : List Bool) : distance (bank v)=8124*v.length ∧
    (bank v).length=8*v.length ∧ finish low (bank v)=low ∧
    elapsed low (bank v)=6118*v.length := by
  induction v with
  | nil => decide +kernel
  | cons d v ih =>
    obtain ⟨a,b,c,e⟩ := one_cell d
    rw [bank,distance_append,List.length_append,finish_append,elapsed_append,a,b,c,e,
      ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,List.length_cons]
    exact ⟨by omega,by omega,rfl,by omega⟩

variable {m : Nat}

theorem complete (b : Block m) :
    distance b.body=width m ∧ b.body.length=count m ∧
    finish low b.body=low ∧ elapsed low b.body=ticks m := by
  obtain ⟨u,v,r,g⟩ := amount true b.inputs
  obtain ⟨w,z,a,y⟩ := amount false b.inputs
  obtain ⟨q,e,i,j⟩ := table b.cells
  have h : distance (record false false)=5736 ∧ (record false false).length=6 ∧
      finish low (record false false)=low ∧ elapsed low (record false false)=4342 :=
    by decide +kernel
  simp only [if_true,Bool.false_eq_true,if_false] at u v g w z y
  simp only [Block.body,distance_append,finish_append,List.length_append,elapsed_append,
    u,v,r,g,w,z,a,q,e,i,j,h.1,h.2.1,h.2.2.1,h.2.2.2,b.rows,b.columns]
  rw [b.rows] at y
  unfold width ticks count
  exact ⟨by omega,by omega,trivial,by omega⟩

end Rule30.HiddenFollow.Phase.Path
