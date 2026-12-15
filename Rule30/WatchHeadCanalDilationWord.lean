import Rule30.WatchHeadCanalDilationClock

/-! A low mode stores five bars in three frames apiece, moving
their five spare blank frames behind the grid. A high mode uses
the ordinary four-frame form. Only the low mode changes the rate. -/
namespace Rule30.SparseTag.Square.Dilation
open Strike (U D)
open Octet (hole neutral)
open Pivot (domain)
set_option maxRecDepth 4500

def tile (p : Bool) := if p then Bars.bar true else hole false++(frame D++frame D)
def block (p : Bool) := copies (tile p) 5
def lead : Bits → Bits
  | [] => []
  | p::xs => block p++lead xs
def spare : Bits → Bits
  | [] => []
  | p::xs => if p then spare xs else copies (hole false) 5++spare xs
def modes : Bits → Bits
  | [] => []
  | p::xs => List.replicate 5 p++modes xs
def lows : Bits → Nat
  | [] => 0
  | p::xs => if p then lows xs else lows xs+1
def base (b : Nat) := List.replicate (5*b) true
def raw (xs w : Bits) := lead xs++(w++spare xs)
def extent (n b : Nat) := Bars.extent n (5*b)
def width (p : Bool) := if p then 280 else 210
def firstMode (v : Bits) := v[7]?.getD false
def read : Nat → Bits → Bits
  | 0,_ => []
  | k+1,v => firstMode v::read k (v.drop (width (firstMode v)))
def unroll : Nat → Bits → Bits
  | 0,v => v
  | k+1,v => unroll k (v.drop (width (firstMode v)))
def gridAt (n b : Nat) (v : Bits) := (unroll b v).take (size n)

theorem occupied (p : Bool) : (block p).length=width p := by
  rw [block,along]
  cases p <;> rfl

theorem mode (p : Bool) (v : Bits) : firstMode (block p++v)=p := by
  cases p <;> rfl

theorem unfoldRaw (xs w : Bits) :
    read xs.length (lead xs++w)=xs ∧ unroll xs.length (lead xs++w)=w := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p xs ih =>
    rw [lead,List.append_assoc,List.length_cons,read,unroll,mode,←occupied,Offset.back,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem recover (n : Nat) (xs w : Bits) (p : domain n w) :
    read xs.length (raw xs w)=xs ∧ gridAt n xs.length (raw xs w)=w := by
  rw [raw,gridAt,(unfoldRaw ..).1,(unfoldRaw xs (w++spare xs)).2,←Pivot.fitted n p,Offset.front]
  exact ⟨rfl,rfl⟩

theorem modeCount (xs : Bits) : (modes xs).length=5*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [modes,List.length_append,List.length_replicate,ih,List.length_cons];omega

theorem highsAppend (xs ys : Bits) : Bars.highs (xs++ys)=Bars.highs xs+Bars.highs ys := by
  induction xs with
  | nil => rw [Bars.highs,List.nil_append,Nat.zero_add]
  | cons p xs ih => rw [List.cons_append,Bars.highs,ih,Bars.highs,Nat.add_assoc]

theorem highCount (xs : Bits) : Bars.highs (modes xs)=5*Bars.highs xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [modes,highsAppend,ih]
    cases p <;> simp [Bars.highs,Bool.toNat,List.replicate] <;> omega

theorem levels (xs : Bits) : lows xs+Bars.highs xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p <;> simp [lows,Bars.highs,Bool.toNat] <;> omega

theorem baseCount (b : Nat) : (base b).length=5*b ∧ Bars.highs (base b)=5*b := by
  have u (k : Nat) : Bars.highs (List.replicate k true)=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,Bars.highs,ih];simp [Nat.add_comm]
  exact ⟨List.length_replicate,u _⟩

theorem padding (xs : Bits) : (spare xs).length=70*lows xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p
    · rw [spare,if_neg (by decide),lows,if_neg (by decide),List.length_append,along,ih,
        show (hole false).length=14 from rfl]
      omega
    exact ih

theorem span (xs : Bits) : (lead xs).length+(spare xs).length=56*(5*xs.length) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [lead,List.length_append,occupied,padding,List.length_cons]
    rw [padding] at ih
    cases p <;> simp [lows,width] <;> omega

theorem length (n : Nat) (xs w : Bits) (p : domain n w) :
    (raw xs w).length=extent n xs.length := by
  have h := span xs
  rw [raw,List.length_append,List.length_append,Pivot.fitted n p,extent,Bars.extent];omega

end Rule30.SparseTag.Square.Dilation
