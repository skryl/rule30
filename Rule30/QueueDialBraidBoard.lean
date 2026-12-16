import Rule30.QueueDialBraidSource
import Rule30.QueueDialSquareBoard
import Rule30.QueueDialReachAge

/-! The board uses one length and two literal bits. Its east ends
at site 4, where the fixed 100 header starts. Every tick counts.
There is no preimage or branch-specific period. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Compass.Pulse (Word)
open Square (machine)
open Tower.Sentry.Canal
open Fast (Clock Top)
open Flare.Focus.Path (live)
open Ruler (frame)

def find (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if size (k+1)≤m then k+1 else find m k

def level (w : Word) := find w.length w.length
def firstBit (w : Word) := (w.drop (Ladder.u (level w)).length).headD false
def secondBit (w : Word) :=
  ((w.drop (Ladder.u (level w)).length).drop (block (level w) false).length).headD false
def cap (x y : Bool) := 8+2*x.toNat+4*y.toNat
def row (n : Nat) (x y : Bool) := lay (-↑(size n)) 0 (cap x y<<<size n)
def encoding := encode (fun w => -↑w.length) (fun w => cap (firstBit w) (secondBit w)<<<w.length)

variable (n : Nat) (x y : Bool)

theorem larger (m : Nat) (h : n<m) : size n<size m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases a : n=m
    · rw [a];exact grows m
    exact Nat.lt_trans (ih (by omega)) (grows m)

theorem levelSize : find (size n) (size n)=n := by
  have g : n≤size n := by
    induction n with
    | zero => omega
    | succ n ih => have := grows n;omega
  suffices ∀k : Nat,n≤k → find (size n) k=n from this _ g
  intro k h
  induction k with
  | zero => rw [show n=0 by omega];rfl
  | succ k ih =>
    rw [find]
    by_cases a : n=k+1
    · rw [a,if_pos (Nat.le_refl _)]
    have z := larger n (k+1) (by omega)
    rw [if_neg (by omega),ih (by omega)]

theorem pins :
    firstBit (tape n x y)=x ∧ secondBit (tape n x y)=y := by
  have e : level (tape n x y)=n := by rw [level,width,levelSize]
  rw [firstBit,secondBit,e]
  simp only [tape,List.append_assoc,List.drop_left]
  rw [←equal n x,List.drop_left]
  obtain ⟨a,h⟩ := starts n x
  obtain ⟨b,g⟩ := starts n y
  rw [h,g]
  exact ⟨rfl,rfl⟩

theorem placed : encoding.row (tape n x y)=row n x y := by
  rw [encoding,Tower.Sentry.Canal.encoded,width,(pins n x y).1,(pins n x y).2];rfl

theorem top : Top (row n x y) 1 (cap x y) := by
  have z : Top (row n x y) (-↑(size n)+1) (cap x y<<<size n) := Tower.Sentry.Canal.upper _ _ _
  have h := z.higher (size n)
  rw [show -↑(size n)+(1:Int)+↑(size n)=1 by omega,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h
  exact h

theorem literal :
    row n x y 2=x ∧ row n x y 3=y ∧
    ∀i,i≠2 → i≠3 → row n x y i=row n false false i := by
  refine ⟨?_,?_,?_⟩
  · have h := top n x y 1
    exact h.trans (by cases x <;> cases y <;> decide)
  · have h := top n x y 2
    exact h.trans (by cases x <;> cases y <;> decide)
  intro i a b
  by_cases g : 1≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [top,top]
    by_cases l : j<4
    · have p : j=0 ∨ j=3 := by omega
      rcases p with rfl|rfl <;> cases x <;> cases y <;> decide
    have u (x y : Bool) : (cap x y).testBit j=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases x <;> cases y <;> decide : cap x y<2^4)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [u,u]
  rw [row,row,lay,lay]
  split
  · rfl
  simp only [Nat.testBit_shiftLeft,decide_eq_false (show ¬size n≤(i- -↑(size n)-1).toNat by omega),Bool.false_and]

def clock : Clock where
  x := row n x y
  d := 4
  P := 1
  E := Binary.age 0 (tape n x y)
  B j := witness (-↑(size n)) 4 (2^j)
  H := by
    have h := (top n x y).higher 3
    rw [show cap x y>>>3=1 by cases x <;> cases y <;> decide] at h
    exact h.returns (k:=0) (P:=1) (by decide)
  L j := by
    rw [Nat.one_mul]
    exact (lower _ _ _).changed 4 j

theorem loaded : Binary.Loaded (clock n x y) machine := by
  have h : (List.ofFn fun i:Fin (Fast.raw machine).length =>
      (cap x y).testBit (3+i.val))=Fast.raw machine := by
    cases x <;> cases y <;> decide +kernel
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←top n]
  change row n x y (4+↑i.val)=_
  congr 1
  omega

theorem advance (k : Nat) (l : live machine (tape n x y) (k+1)) :
    let c := clock n x y
    let t := strobe n x y k
    let s := state n x y k
    Binary.State c s t ∧ Binary.parse c 3 (c.row t) k s.tape=true ∧
    ∃ r,0<r ∧ (∀z,Binary.Move c [2,1] (c.row t) z ↔ z=r) ∧
      t+r=strobe n x y (k+1) ∧ Binary.State c (CTS.next s) (t+r) :=
  Binary.move (loaded n x y) rfl l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
