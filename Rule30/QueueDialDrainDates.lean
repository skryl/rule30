import Rule30.QueueDialDrain

/-! At equal lengths all positive pairs have the same final
command number and generated singleton. Varying only the placement
of earlier writes moves its true launch to a different strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
open Corridor (table Band)
open Compass.Pulse (Word)
open Train (ones)

def digits : Word → Nat
  | [] => 0
  | b::xs => b.toNat+64*digits xs

def blank (r : Nat) : Word := List.replicate r false
def width (n : Nat) := 14*64^n
def pad (n : Nat) := 5017+1066*(1+2*width n)
def step (n r : Nat) := cmd n (pad n) r
def endAge (n r : Nat) := Binary.age (step n r) [true]
def base (n r : Nat) := Binary.age 0 (word (blank n) (pad n) (blank r))
def latest (n r : Nat) := endAge n r-base n r
def input (xs ys : Word) := word xs (pad xs.length) ys
def rank (xs ys : Word) := step xs.length ys.length
def appointment (xs ys : Word) := Binary.elapsed table (input xs ys) (rank xs ys)

variable (xs ys : Word)

theorem injective (l : xs.length=ys.length) (d : digits xs=digits ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons b xs ih =>
    cases ys with
    | nil => simp at l
    | cons a ys =>
      rw [digits,digits] at d
      simp only [List.length_cons] at l
      cases b <;> cases a <;> simp [Bool.toNat] at d <;> first | omega | congr 1;apply ih <;> omega

theorem bounded : digits xs < 64^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons,Nat.pow_succ,digits]
    cases b <;> simp [Bool.toNat] <;> omega

theorem zeros (l : ones ys=0) : ys=blank ys.length := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    rw [ones] at l
    cases b
    · have g := ih (by omega)
      rw [List.length_cons,blank,List.replicate_succ]
      exact congrArg (List.cons false) g
    change 1+_=0 at l
    omega

private theorem timingWeight (w : Word) :
    Binary.body (timing xs ++ w)=
    Binary.body (timing (blank xs.length) ++ w)+7*digits xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,blank,List.replicate_succ]
    unfold blank at ih
    cases b <;> simp only [timing,List.cons_append,Binary.body,digits,
      Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem age (l : ones ys=0) :
    Binary.age 0 (input xs ys)=base xs.length ys.length+14*digits xs := by
  unfold input base word
  rw [List.append_assoc,List.append_assoc,Binary.age,Binary.age,timingWeight]
  conv => lhs;rw [zeros ys l]
  simp only [Nat.pow_zero,Nat.one_mul]
  omega

theorem head (l : ones ys=0) :
    Flare.Focus.Path.state table (input xs ys) (rank xs ys)=last 0 := by
  change atStep xs (pad xs.length) ys (rank xs ys)=_
  rw [rank,step,generated,l]

theorem gap (n r : Nat) : 4*2^step n r ≤ latest n r := by
  let w := word (blank n) (pad n) (blank r)
  have b := (Binary.bounds w).2
  have a : w.length≤step n r := by
    unfold w
    rw [size,blank,blank,List.length_replicate,List.length_replicate]
    unfold step cmd
    omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ a)
  have q := Nat.two_pow_pos (step n r)
  rw [Nat.pow_succ] at h
  change _ ≤ (2^step n r*9 - 1*(2*Binary.body w+5))
  omega

theorem planned (l : ones ys=0) :
    appointment xs ys + 14*digits xs = latest xs.length ys.length := by
  have b := bounded xs
  have a : 14*digits xs≤latest xs.length ys.length := by
    have y : 6*xs.length+2≤step xs.length ys.length := by unfold step cmd count;omega
    have z := Nat.pow_le_pow_right (by decide : 0<2) y
    rw [Nat.pow_add, Nat.pow_mul,show (2:Nat)^6=64 by decide] at z
    have q := gap xs.length ys.length
    omega
  rw [appointment,Binary.elapsed,head xs ys l,age xs ys l]
  change endAge xs.length ys.length-(base xs.length ys.length+14*digits xs)+14*digits xs=_
  unfold latest at *
  omega

theorem ample (n r : Nat) :
    5000+1066*(1+2*width n)≤Corridor.depth (step n r+1) ∧
    Corridor.depth (step n r+1)+6≤1066*latest n r := by
  obtain ⟨a,b⟩ := Corridor.bounds (step n r+1)
  constructor
  · unfold step cmd count pad at *
    omega
  rw [Nat.pow_succ] at b
  have := gap n r
  have := Nat.two_pow_pos (step n r)
  omega

def layout (n r d : Nat) : Band where
  cmd := step n r
  last := latest n r
  count := width n
  room := Corridor.depth (step n r+1)+r+1+d
  wide := (ample n r).1
  late := (ample n r).2
  enough := by omega

def band (xs ys : Word) := layout xs.length ys.length (digits xs)

theorem inside (l : ones ys=0) :
    appointment xs ys≤(band xs ys).last ∧
    (band xs ys).last≤appointment xs ys+(band xs ys).count := by
  have g := planned xs ys l
  have b := bounded xs
  simp only [band,layout]
  unfold width
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
