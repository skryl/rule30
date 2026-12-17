import Rule30.BobbinLogicCapacityWord

/-! Charge a fixed-size block of commands for touching the final
marker. A block with a long remaining margin has two possibilities.
It pays for the whole margin or its weight is bounded. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
variable {α : Type}

def block (P : Word) (C : Nat) := C*(P.length+1)+1

def Ledger (P u : Word) (f : Nat → α) (g : Nat → Nat) :=
  ∀a b c : Word,u=a++b++c → g (a.length+b.length)≤g a.length+c.length →
    f a.length=f (a.length+b.length) → weight P b≤2*b.length

theorem smallBlock (pool : List α) (f : Nat → α) (g : Nat → Nat)
    (P u v : Word) (R : Nat) (use : ∀i,i≤u.length → f i∈pool)
    (mono : ∀i j,i≤j → g i≤g j)
    (h : Ledger P (u++v) f g) (room : R≤v.length) (l : u.length=block P pool.length) :
    R*weight P u ≤ R*(3*u.length)+(g u.length-g 0)*(block P pool.length*(P.length+1)) := by
  by_cases few : g u.length≤g 0+R
  · have sparse : Sparse P (u++[]) 0 f := by
      intro a b c e _ same
      rw [List.append_nil] at e
      apply h a b (c++v) (by rw [e,List.append_assoc]) _ same
      have bound : a.length+b.length≤u.length := by rw [e,List.length_append,List.length_append];omega
      have := mono _ _ bound
      have := mono 0 a.length (Nat.zero_le _)
      rw [List.length_append];omega
    have c := chunk pool f P u [] 0 use (by simp) sparse
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    unfold block at l
    omega
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (by omega) (by rw [←l];exact cheap _ _)

/-- R is the number of final letters reserved. The additive error
covers the last incomplete block and this reserved margin. -/
theorem ledger (pool : List α) (f : Nat → α) (g : Nat → Nat)
    (P u : Word) (R : Nat) (use : ∀i,i≤u.length → f i∈pool)
    (mono : ∀i j,i≤j → g i≤g j) (h : Ledger P u f g) :
    R*weight P u ≤ R*(3*u.length+(R+block P pool.length)*(P.length+1))+
      (g u.length-g 0)*(block P pool.length*(P.length+1)) := by
  let T := block P pool.length
  generalize a : u.length=n
  induction n using Nat.strongRecOn generalizing u f g with
  | ind n ih =>
    by_cases small : n≤R+T
    · apply Nat.le_trans _ (Nat.le_add_right _ _)
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (Nat.le_trans (cheap _ _) (Nat.mul_le_mul_right _
        (Nat.le_trans (Nat.le_of_eq a) small))) (Nat.le_add_left _ _)
    let v := u.take T
    let w := u.drop T
    have l : v.length=T := List.length_take_of_le (by omega)
    have r : w.length=n-T := by rw [show w=u.drop T from rfl,List.length_drop,a]
    have cut : u=v++w := (List.take_append_drop ..).symm
    have p := smallBlock pool f g P v w R (fun i e => use _ (by omega))
      mono (by rwa [←cut]) (by omega) l
    have live : 0<T := Nat.succ_pos _
    have q := ih w.length (by omega) (fun i => f (T+i)) (fun i => g (T+i)) w
      (fun i e => use _ (by omega)) (fun i j e => mono _ _ (by omega)) (by
        intro x y z d k j
        apply h (v++x) y z (by rw [cut,d];simp only [List.append_assoc])
        · rw [List.length_append,l,Nat.add_assoc T x.length y.length];exact k
        rw [List.length_append,l,Nat.add_assoc T x.length y.length]
        exact j) rfl
    dsimp only at q
    rw [l] at p
    rw [show T+w.length=n by omega,Nat.add_zero T] at q
    have left := mono 0 T (by omega)
    have right := mono T n (by omega)
    have together : (g T-g 0)+(g n-g T)=g n-g 0 := by omega
    have tot : 3*n=3*T+3*w.length := by omega
    rw [cut,weight_add,Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add p q)
    rw [Nat.add_add_add_comm,←Nat.add_mul,together,←Nat.mul_add,tot,
      Nat.add_assoc (3*T)]
    exact Nat.le_refl _

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
