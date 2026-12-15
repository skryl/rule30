import Rule30.CompassBellCrestLoomSimulation

/-!
Every layout has one fixed source size, one fixed number of
records and a linear bound on the complete installed patch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom

def count : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | h+1,n,t => stride (h+1)*n+t+count h n (2*t)

def total (h n : Nat) := if n=0 then 0 else h+count h n 1

theorem seedSize (h : Nat) (xs : Data) :
    (seed h xs).length=8*(h+stride h*xs.length+1) := by
  rw [seed,List.length_append,labelSize,tapeSize,show [true].length=1 by rfl]
  omega

theorem traceSize (h : Nat) (xs : Data) (n : Nat) :
    (trace h xs n).length=count h xs.length n := by
  induction h generalizing xs n with
  | zero => rfl
  | succ h ih =>
    rw [trace,List.length_append,List.length_append,batchSize,wait,List.length_replicate,
      ih,count,down,List.length_map]

theorem scriptSize (h : Nat) (xs : Data) :
    (script (seed h xs)).length=total h xs.length := by
  by_cases l : xs=[]
  · subst xs;rw [empty];rfl
  rw [layout h l,plan,List.length_append,traceSize,wait,List.length_replicate,
    total,if_neg (by simp [l])]

theorem expansion (h : Nat) : 2*stride h≤stride (h+1) := by
  cases h
  · decide
  case succ h =>
    rw [stride,stride,show depth (h+1+1)=2*(depth (h+1)+1) from rfl];omega

theorem room (h : Nat) : 2^h≤stride h := by
  induction h with
  | zero => decide
  | succ h ih => have := expansion h;rw [Nat.pow_succ];omega

theorem limitCount (h n t : Nat) :
    count h n t+t≤2*(stride h*n)+2^h*t := by
  induction h generalizing t with
  | zero => rw [count,Nat.pow_zero,Nat.one_mul];omega
  | succ h ih =>
    have q := ih (2*t)
    have e := Nat.mul_le_mul_right n (expansion h)
    rw [Nat.mul_assoc] at e
    rw [count,Nat.pow_succ,Nat.mul_assoc (2^h)]
    omega

theorem linear (h : Nat) (xs : Data) :
    8*(script (seed h xs)).length≤3*(seed h xs).length := by
  rw [scriptSize,seedSize,total]
  split
  · omega
  next e =>
    have q := limitCount h xs.length 1
    have p := Nat.mul_le_mul_left (stride h) (show 1≤xs.length by omega)
    rw [Nat.mul_one] at p q
    have := room h
    omega

theorem space (h : Nat) (xs : Data) :
    (code.data (seed h xs)).length≤100344+61606*(seed h xs).length := by
  rw [patch];have := linear h xs;omega

theorem constantSize (h : Nat) {xs ys : Data} (l : xs.length=ys.length) :
    (code.data (seed h xs)).length=(code.data (seed h ys)).length := by
  rw [patch,patch,scriptSize,scriptSize,seedSize,seedSize,l]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
