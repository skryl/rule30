import Rule30.QuickStopStream

/-! An eventually neutral stream uses a single period-143 exterior.
One complete trial cycle costs at most 143 cells of western patch. -/
namespace Rule30.Quick.Stop
open Decade (Pair Rail push pairs pull rewind)

def turn (w : Nat) := ((w >>> 1) &&& 1023) ||| ((w &&& 1) <<< 10)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2),p.1)

def column : Nat → Nat × Nat
  | 0 => (0x7c3,0x38)
  | i+1 => inverse (column i)

def field (t i : Nat) : Pair :=
  ((column i).1.testBit (t%11),(column i).2.testBit (t%11))

def background (i : Nat) := (field 0 (i+5)).1

private theorem bit (w t : Nat) :
    (turn w).testBit (t%11)=w.testBit ((t+1)%11) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 1023=2^10-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%11<10
  · simp [h,show ¬10≤t%11 by omega,show 1+t%11=(t+1)%11 by omega]
  simp [show t%11=10 by omega,show (t+1)%11=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (field (t+1) i).1 (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,push,localRule]

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

theorem spatial (i : Nat) : column (i+143+5)=column (i+5) := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [Nat.succ_add,Nat.succ_add,Nat.succ_add i 5,column,ih];rfl

theorem periodic (i : Nat) : background (i+143)=background i := by
  simp only [background,field,spatial]

theorem read_mod (i : Nat) : background (i%143)=background i := by
  by_cases h : i<143
  · rw [Nat.mod_eq_of_lt h]
  rw [show i%143=(i-143)%143 by omega,read_mod (i-143),
    ←periodic,show i-143+143=i by omega]
termination_by i

theorem terminal {p : Stream} {n : Nat} (stop : ∀ j,n≤j → p j=false)
    (i t : Nat) (l : 11*n≤t) : columnsAt p i t=field t i := by
  induction i generalizing t with
  | zero => rw [columnsAt,schedule,stop _ (by omega)];rfl
  | succ i ih => rw [columnsAt,ih _ (by omega),ih _ l,backward]

def shift : Nat → Nat
  | 0 => 0
  | 1 => 18
  | 2 => 28
  | 3 => 33
  | 4 => 44
  | 5 => 54
  | 6 => 59
  | 7 => 70
  | 8 => 80
  | 9 => 85
  | 10 => 96
  | _ => 143

def band (j : Nat) : Rail := fun i => (field (11-j) (i+shift j+5)).1

def Staged (r : Rail) (a j : Nat) := ∀ i,r (i+shift j+a)=band j i

private theorem merge : ∀ j : Fin 11,∀ u v : Bool,
    let d := shift (j.val+1)-shift j.val
    shift (j.val+1)=d+shift j.val ∧
    pairs (band j.val) (u,v) d=field (10-j.val) (d+shift j.val+5) := by
  decide +kernel

theorem Staged.back {r : Rail} {a j : Nat} (h : Staged r a j) (l : j<11) (q : Pair) :
    Staged (pull r q) a (j+1) := by
  let d := shift (j+1)-shift j
  have e (i : Nat) :
      pairs r q (i+shift j+a)=pairs (band j) (pairs r q (shift j+a)) i := by
    induction i with
    | zero => rw [Nat.zero_add];rfl
    | succ i ih => rw [Nat.succ_add,Nat.succ_add,pairs,ih,h];rfl
  have m : shift (j+1)=d+shift j ∧
      pairs r q (d+shift j+a)=field (10-j) (d+shift j+5) := by
    rw [e]
    exact merge ⟨j,l⟩ (pairs r q (shift j+a)).1 (pairs r q (shift j+a)).2
  have g (i : Nat) :
      pairs r q (i+d+shift j+a)=field (10-j) (i+d+shift j+5) := by
    induction i with
    | zero => rw [Nat.zero_add];exact m.2
    | succ i ih =>
      rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,Nat.succ_add (i+d+shift j) 5,
        pairs,ih,h,backward (10-j) (i+d+shift j+5),show 10-j+1=11-j by omega]
      rfl
  intro i
  rw [band,m.1,←Nat.add_assoc,show 11-(j+1)=10-j by omega]
  exact congrArg Prod.fst (g i)

def Aligned (r : Rail) (a : Nat) := ∀ i,r (i+a)=background i

theorem Aligned.feed {r : Rail} {a : Nat} (h : Aligned r a) (b : Bool) :
    Aligned (feed b r) (a+143) := by
  have u (j : Nat) (l : j≤11) : Staged (rewind r (drive b) (11-j) j) a j := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [rewind,show 11-(j+1)+1=11-j by omega]
      exact (ih (by omega)).back l _
  intro i
  have y := u 11 (by omega) i
  rw [show shift 11=143 by rfl,show i+143+a=i+(a+143) by omega] at y
  exact y.trans (periodic i)

theorem bounded {p : Stream} (n k : Nat) (stop : ∀ j,k+n≤j → p j=false) :
    Aligned (ground p (11*k)) (5+143*n) := by
  induction n generalizing k with
  | zero =>
    intro i
    rw [ground,terminal (n:=k) stop _ _ (by omega)]
    simp only [background,field,show 11*k%11=0 by omega]
  | succ n ih =>
    rw [←cycle,Nat.mul_succ 143,←Nat.add_assoc]
    exact (ih (k+1) (fun j e => stop _ (by omega))).feed _

end Rule30.Quick.Stop
