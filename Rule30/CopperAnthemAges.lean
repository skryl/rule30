import Rule30.CopperAnthemQuiet

/-! Changing a repeated block adds an odd geometric sum times a power of two. The two displacements share that same odd factor. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

def weight : Nat → Nat
  | 0 => 0
  | j+1 => 1+256*weight j

theorem oddWeight (j : Nat) (h : 0<j) : weight j%2=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  rw [weight]
  omega

theorem copies (j : Nat) (v : Word) :
    body (Weave.input (List.replicate j true++v))=
      body (Weave.input (List.replicate j false++v))+weight j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have before (b : Bool) : Weave.input (List.replicate (j+1) b++v)=
        Weave.letter b ++ Weave.input (List.replicate j b++v) := by
      rw [List.replicate_succ,List.cons_append,Weave.input,List.flatMap_cons]
      rfl
    rw [before,before,Queue.Binary.appended,Queue.Binary.appended,weight,
      show body (Weave.letter true)=257 from rfl,show body (Weave.letter false)=256 from rfl,
      show (Weave.letter true).length=8 from rfl,show (Weave.letter false).length=8 from rfl]
    omega

theorem difference (u v : Word) (j : Nat) :
    age 0 (Weave.input (u++(List.replicate j true++v)))=
      age 0 (Weave.input (u++(List.replicate j false++v)))+weight j*2^(8*u.length+1) := by
  have split (w : Word) : Weave.input (u++w)=Weave.input u++Weave.input w := List.flatMap_append
  rw [split,split,age,age,Queue.Binary.appended (Weave.input u),Queue.Binary.appended (Weave.input u),
    copies,Weave.length,Nat.mul_add (2^(8*u.length)),Nat.pow_succ,←Nat.mul_assoc,
    Nat.mul_comm (weight j)]
  omega

variable (h n : Nat)
def s := 16*R h+1
def grid : Grid where
  k := K h n
  r := 1
  s := s h
  lt := by unfold s;have := pos h;omega
  room := by unfold s K before;have := pos h;omega

def factor := weight (R h)
theorem factorOdd : factor h%2=1 := oddWeight _ (pos h)

variable (x y : Bool)
theorem xCost : age 0 (tape h true y)=age 0 (tape h false y)+factor h*(grid h n).u :=
  difference [] (expand h [true,y,false,false]) (R h)

theorem yCost : age 0 (tape h x true)=age 0 (tape h x false)+factor h*(grid h n).v := by
  let u := expand h [x,true]
  let v := expand h [false,false]
  have a (b : Bool) : word h x b=u++(List.replicate (R h) b++v) := by
    simp only [u,v,word,expand,small,List.flatMap_cons,List.flatMap_nil,block,
      List.append_assoc,List.nil_append]
  have b : 8*u.length+1=s h := by
    unfold u s
    rw [length]
    simp
    omega
  rw [tape,tape,a,a,difference,b]
  rfl

theorem affine :
    age 0 (tape h x y)=age 0 (tape h false false)+factor h*(grid h n).diff x y := by
  cases x <;> cases y
  · simp [Grid.diff]
  · rw [yCost h n false];simp [Grid.diff]
  · rw [xCost h n false];simp [Grid.diff]
  rw [yCost h n true,xCost h n false]
  simp [Grid.diff,Nat.add_assoc,Nat.mul_add]

theorem short : age 0 (tape h x y)≤2^K h n := by
  have l : (tape h x y).length+1+3≤K h n := by
    rw [tape,Weave.length,size]
    have := pos h
    unfold K before
    omega
  have b := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) l
  rw [Nat.pow_add,show 2^3=8 from rfl] at b
  rw [age,Nat.pow_zero,Nat.one_mul]
  have := (Queue.Binary.bounds (tape h x y)).2
  have := Nat.two_pow_pos ((tape h x y).length+1)
  omega

end Rule30.Copper.Anthem
