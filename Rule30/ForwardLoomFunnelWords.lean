import Rule30.CompassQueueFlareFocusPath

/-! A literal tape with an arbitrary number of blocks. Each
block carries one free bit in the phase whose rule is empty.
The only way to make the first 11 is to process a generated 1. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

def packet : Word := [true,true]
def program : CTS.Program := ⟨4,by decide,fun i =>
  match i.val with
  | 0 => []
  | 1 => [true]
  | _ => packet⟩
def target : Plan.Target :=
  ⟨program,⟨2,by decide⟩,2,by decide,by decide⟩

def words : Word → Bool → Word
  | [],v => [false,v]
  | a::xs,v => a::false::false::false::words xs v
def size (m : Nat) := 4*m+2
def index (m : Nat) := 12*m+4
def flat (m : Nat) (v : Bool) := words (List.replicate m false) v
def baseAge (m : Nat) (v : Bool) := launch 0 (flat m v)
def shift : Word → Nat
  | [] => 0
  | a::xs => 2*a.toNat+4096*shift xs

variable (xs : Word) (v : Bool)

theorem length : (words xs v).length=size xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [words,List.length_cons,List.length_cons,List.length_cons,List.length_cons,ih]
    unfold size
    rw [List.length_cons]
    omega

theorem rankEq : body (words xs v)=body (flat xs.length v)+shift xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [words,List.length_cons,show flat (xs.length+1) v=
      false::false::false::false::flat xs.length v from rfl,shift]
    simp only [body,ih,Bool.toNat_false]
    omega

theorem age : launch 0 (words xs v)=baseAge xs.length v+shift xs := by
  rw [baseAge,formula,formula,rankEq,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  omega

theorem contribution (m : Nat) : baseAge m true=baseAge m false+2^index m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [baseAge,baseAge,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at ih ⊢
    rw [show flat (m+1) true=false::false::false::false::flat m true from rfl,
      show flat (m+1) false=false::false::false::false::flat m false from rfl,
      show index (m+1)=index m+12 by unfold index;omega,Nat.pow_add,
      show 2^12=4096 from rfl]
    simp only [body,Bool.toNat_false]
    omega

theorem distinct {xs ys : Word} (l : xs.length=ys.length) (e : shift xs=shift ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons b xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys =>
      simp only [List.length_cons] at l
      rw [shift,shift] at e
      cases b <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at e
      · rw [ih (ys:=ys) (by omega) (by omega)]
      · omega
      · omega
      rw [ih (ys:=ys) (by omega) (by omega)]

end Rule30.ForwardLoom.Funnel
