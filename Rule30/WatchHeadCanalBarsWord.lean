import Rule30.WatchHeadCanalOffsetResult

/-! Four raw frames select DD or UDUD. In the next generation,
both are rewritten to DD. The long form consumes fourteen more
actual commands and writes two more tokens in the initial pass. -/
namespace Rule30.SparseTag.Square.Bars
open Strike (U D)
open Octet (hole neutral)
open Depth (Walk)
set_option maxRecDepth 4500

def option (p : Bool) := if p then frame U else hole false
def bar (p : Bool) := option p++(frame D++(option p++frame D))
def lettersAt (p : Bool) : Line := if p then [U,D,U,D] else [D,D]

def packed : Bits → Bits
  | [] => []
  | p::xs => bar p++packed xs
def tokens : Bits → Line
  | [] => []
  | p::xs => lettersAt p++tokens xs
def highs : Bits → Nat
  | [] => 0
  | p::xs => p.toNat+highs xs

def pairs : Nat → Line
  | 0 => []
  | k+1 => [D,D]++pairs k

def read : Nat → Bits → Bits
  | 0,_ => []
  | k+1,x => x[7]?.getD false::read k (x.drop 56)

def input (xs w : Bits) := packed xs++w
def extent (n b : Nat) := 56*b+size n

theorem short : Sweep 0 (bar false) 0 (stream [D,D]) False := by
  have c := (neutral false).join ((written D).join ((neutral false).join (written D)))
  exact c.iff (by simp)

theorem loadBar (p : Bool) : Sweep 0 (bar p) 0 (stream (lettersAt p)) False := by
  cases p
  · exact short
  exact load [U,D,U,D]

theorem rewriteBar (p : Bool) : Pass 0 (lettersAt p) 0 [D,D] False := by
  cases p
  · exact (check 0 [D,D]).iff (by decide +kernel)
  exact (check 0 [U,D,U,D]).iff (by decide +kernel)

theorem warm (xs : Bits) : Sweep 0 (packed xs) 0 (stream (tokens xs)) False := by
  induction xs with
  | nil => exact idle _
  | cons x xs h =>
    rw [packed,tokens,stream_append]
    exact ((loadBar x).join h).iff (by simp)

theorem cool (xs : Bits) : Pass 0 (tokens xs) 0 (pairs xs.length) False := by
  induction xs with
  | nil => exact idle _
  | cons x xs h =>
    rw [tokens,List.length_cons,pairs]
    exact app (rewriteBar x) h

theorem keep (b : Nat) : Pass 0 (pairs b) 0 (pairs b) False := by
  induction b with
  | zero => exact idle _
  | succ b ih =>
    rw [pairs]
    exact app (rewriteBar false) ih

theorem sizeBar (p : Bool) : (bar p).length=56 := by cases p <;> rfl
theorem sizeWord (xs : Bits) : (packed xs).length=56*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs h => rw [packed,List.length_append,sizeBar,h,List.length_cons];omega

theorem sizeTokens (xs : Bits) : (tokens xs).length=2*xs.length+2*highs xs := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    rw [tokens,List.length_append,h,List.length_cons,highs]
    cases x <;> simp [lettersAt,Bool.toNat] <;> omega

theorem sizePairs (b : Nat) : (pairs b).length=2*b := by
  induction b with
  | zero => rfl
  | succ b h =>
    rw [pairs,List.length_append,h];simp;omega

theorem sizeInput (n : Nat) (xs w : Bits) (p : Pivot.domain n w) :
    (input xs w).length=extent n xs.length := by
  rw [input,List.length_append,sizeWord,Pivot.fitted n p];rfl

theorem recover (xs w : Bits) :
    read xs.length (input xs w)=xs ∧ (input xs w).drop (56*xs.length)=w := by
  constructor
  · induction xs with
    | nil => rfl
    | cons p xs h =>
      rw [input,packed,List.append_assoc,List.length_cons,read,
        show (bar p++(packed xs++w))[7]?.getD false=p by cases p <;> rfl,
        ←sizeBar p,Offset.back]
      exact congrArg (List.cons p) h
  rw [input,←sizeWord,Offset.back]

theorem small (xs : Bits) : highs xs≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs h => cases p <;> simp [highs,Bool.toNat] <;> omega

theorem realize (b j : Nat) (l : j≤b) :
    ∃xs,xs.length=b ∧ highs xs=j := by
  induction b generalizing j with
  | zero => exact ⟨[],rfl,by rw [highs];omega⟩
  | succ b ih =>
    cases j with
    | zero =>
      obtain ⟨xs,e,h⟩ := ih 0 (Nat.zero_le _)
      exact ⟨false::xs,by rw [List.length_cons,e],by rw [highs,h];rfl⟩
    | succ j =>
      obtain ⟨xs,e,h⟩ := ih j (by omega)
      exact ⟨true::xs,by rw [List.length_cons,e],by rw [highs,h];simp [Nat.add_comm]⟩

end Rule30.SparseTag.Square.Bars
