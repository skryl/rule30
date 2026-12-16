import Rule30.DoubleRelayBobbinTrackMirrorShift

/-! For two equal-width records U and V, a single residue suffices to exchange their multiplicities without changing the total body modulo M. Each count occurs twice in the actual counter input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def copies (U : Word) : Nat → Word
  | 0 => []
  | n+1 => U++copies U n

def pair (U V : Word) (a b : Nat) := copies U a ++ copies V b
def loss (U V : Word) (n : Nat) := Queue.body (copies V n)-Queue.body (copies U n)

variable {U V W Z' : Word} {a b M : Nat}

theorem copy_add (U : Word) (a b : Nat) :
    copies U (a+b)=copies U a++copies U b := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem copy_length (U : Word) (a : Nat) :
    (copies U a).length=U.length*a := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem copy_order (h : Fits U V) (n : Nat) :
    Fits (copies U n) (copies V n) := by
  induction n with
  | zero => exact Fits.refl _
  | succ n ih => exact h.join ih

theorem balance (h : Fits U V) (a b : Nat) :
    Queue.body (pair U V a b)+loss U V a=Queue.body (copies V (a+b)) := by
  have l := copy_order h a
  rw [pair,copy_add,Queue.append,Queue.append,l.1,loss]
  have := l.2
  omega

theorem ordered (h : Fits U V) (e : a≤b) :
    Fits (pair U V b a) (pair U V a b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pair,pair,copy_add U,show copies V (a+d)=copies V d++copies V a by
    rw [Nat.add_comm a d,copy_add],←List.append_assoc]
  exact ((copy_order h d).left _).right _

def Matches (M : Nat) (U V : Word) := Fits U V ∧ Queue.body U%M=Queue.body V%M

theorem Matches.refl (M : Nat) (U : Word) : Matches M U U := ⟨Fits.refl _,rfl⟩

theorem Matches.join (x : Matches M U V) (y : Matches M W Z') :
    Matches M (U++W) (V++Z') := by
  refine ⟨x.1.join y.1,?_⟩
  rw [Queue.append,Queue.append,x.1.1,Nat.add_mod,x.2,Nat.mul_mod,
    y.2,←Nat.mul_mod,←Nat.add_mod]

theorem exchange (h : Fits U V) (e : a≤b) (g : loss U V a%M=loss U V b%M) :
    Matches M (pair U V b a) (pair U V a b) := by
  refine ⟨ordered h e,?_⟩
  have d := balance h a b
  have u := balance h b a
  rw [Nat.add_comm b a] at u
  have k := Nat.mod_add_div (loss U V a) M
  have l := Nat.mod_add_div (loss U V b) M
  have v : Queue.body (pair U V b a)+M*(loss U V b/M)=
      Queue.body (pair U V a b)+M*(loss U V a/M) := by omega
  exact (Nat.add_mul_mod_self_left ..).symm.trans
    ((congrArg (·%M) v).trans (Nat.add_mul_mod_self_left ..))

theorem common (U V : Word) {a b k : Nat} (e : a≤b) (h : k≤U.length*a) :
    (pair U V b a).take k=(pair U V a b).take k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pair,pair,copy_add U,List.append_assoc]
  have s : k≤(copies U a).length := by rwa [copy_length]
  rw [List.take_append_of_le_length s,List.take_append_of_le_length s]

end Rule30.DoubleRelay.Bobbin.Track.Mirror
