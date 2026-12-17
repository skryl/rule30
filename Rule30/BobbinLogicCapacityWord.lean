import Rule30.BobbinLogicProduction

/-! A segment that revisits a format cannot have positive excess
weight while the remaining queue is long. Bound total weight by
cutting into finite segments and reserving a final margin. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
variable {α : Type}

private theorem last (f : Nat → α) (n : Nat) :
    ∃k,k≤n ∧ f k=f 0 ∧ ∀i,i≤n → k<i → f i≠f 0 := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl,by intros;omega⟩
  | succ n ih =>
    by_cases a : f (n+1)=f 0
    · exact ⟨n+1,Nat.le_refl _,a,by intros;omega⟩
    obtain ⟨k,h,e,b⟩ := ih
    refine ⟨k,by omega,e,?_⟩
    intro i l v
    by_cases d : i=n+1
    · rwa [d]
    exact b i (by omega) v

/-- A last visit to the starting format pays for every step so far
at rate two. Pay at most B once to move to a smaller set of formats. -/
theorem envelope (pool : List α) (f : Nat → α) (v : Nat → Nat) (n B : Nat)
    (use : ∀i,i≤n → f i∈pool)
    (inc : ∀i,i<n → v (i+1)≤v i+B)
    (same : ∀i j,i≤j → j≤n → f i=f j → v j≤v i+2*(j-i)) :
    v n≤v 0+2*n+pool.length*B := by
  classical
  generalize t : pool.length=r
  induction r using Nat.strongRecOn generalizing pool f v n with
  | ind r ih =>
    obtain ⟨k,l,a,d⟩ := last f n
    have stop := same 0 k (by omega) l a.symm
    by_cases eq : k=n
    · subst k;omega
    have mem := use 0 (by omega)
    have len : (pool.erase (f 0)).length+1=r := by
      have pos := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem mem];omega
    have tail := ih _ (Nat.lt_of_succ_le (Nat.le_of_eq len)) (pool.erase (f 0))
      (fun i => f (k+1+i)) (fun i => v (k+1+i)) (n-(k+1))
      (fun i u => (List.mem_erase_of_ne (d _ (by omega) (by omega))).mpr (use _ (by omega)))
      (fun i u => inc (k+1+i) (by omega)) (fun i j h u e => by
        have p := same (k+1+i) (k+1+j) (by omega) (by omega) e
        rwa [show k+1+j-(k+1+i)=j-i by omega] at p) rfl
    dsimp only at tail
    rw [Nat.add_sub_of_le (by omega : k+1≤n),Nat.add_zero] at tail
    have := inc k (by omega)
    rw [←len,Nat.succ_mul _ B]
    omega

/-- The tail of a phase-four run, after the first write. K bounds
pops per source letter of eight commands. -/
def Sparse (P u : Word) (K : Nat) (f : Nat → α) :=
  ∀a b c : Word,u=a++b++c → K*b.length≤c.length →
    f a.length=f (a.length+b.length) → weight P b≤2*b.length

theorem chunk (pool : List α) (f : Nat → α) (P u v : Word) (K : Nat)
    (use : ∀i,i≤u.length → f i∈pool)
    (space : K*u.length≤v.length) (h : Sparse P (u++v) K f) :
    weight P u≤2*u.length+pool.length*(P.length+1) := by
  have a : ∀i,i<u.length →
      weight P (u.take (i+1))≤weight P (u.take i)+(P.length+1) := by
    intro i l
    rw [List.take_succ_eq_append_getElem l,weight_add]
    exact Nat.add_le_add_left (light _ _) _
  have b : ∀i j,i≤j → j≤u.length → f i=f j →
      weight P (u.take j)≤weight P (u.take i)+2*(j-i) := by
    intro i j l r e
    let w := (u.drop i).take (j-i)
    have len : w.length=j-i := List.length_take_of_le (by rw [List.length_drop];omega)
    have y : (u.take i).length=i := List.length_take_of_le (by omega)
    have z : u.take j=u.take i++w := by
      have m := List.take_add (l:=u) (i:=i) (j:=j-i)
      rwa [Nat.add_sub_of_le l] at m
    have big := Nat.le_trans (Nat.mul_le_mul_left K (show w.length≤u.length by omega)) space
    have d := h (u.take i) w (u.drop j++v)
      (by rw [←z,←List.append_assoc,List.take_append_drop])
      (by rw [List.length_append];omega) (by rw [len,y,Nat.add_sub_of_le l];exact e)
    rw [z,weight_add]
    omega
  have e := envelope pool f (fun i => weight P (u.take i)) u.length (P.length+1) use a b
  dsimp only at e
  rw [List.take_length,List.take_zero,show weight P []=0 by rfl,Nat.zero_add] at e
  exact e

def allowance (P : Word) (C K : Nat) := (K+1)*(C*(P.length+1)+1)*(P.length+1)

theorem cheap (P u : Word) : weight P u≤u.length*(P.length+1) := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons b u ih =>
    rw [List.length_cons,Nat.succ_mul,show b::u=[b]++u from rfl,weight_add,Nat.add_comm]
    exact Nat.add_le_add ih (light _ _)

theorem total (pool : List α) (f : Nat → α) (P u : Word) (K : Nat)
    (use : ∀i,i≤u.length → f i∈pool) (h : Sparse P u K f) :
    weight P u≤3*u.length+allowance P pool.length K := by
  let T := pool.length*(P.length+1)+1
  generalize a : u.length=n
  induction n using Nat.strongRecOn generalizing u f with
  | ind n ih =>
    by_cases small : n≤(K+1)*T
    · exact Nat.le_trans (Nat.le_trans (cheap _ _) (Nat.mul_le_mul_right _
        (Nat.le_trans (Nat.le_of_eq a) small))) (Nat.le_add_left _ _)
    rw [Nat.succ_mul] at small
    let v := u.take T
    let w := u.drop T
    have l : v.length=T := List.length_take_of_le (by omega)
    have r : w.length=n-T := by rw [show w=u.drop T from rfl,List.length_drop,a]
    have cut : u=v++w := (List.take_append_drop ..).symm
    have p := chunk pool f P v w K (fun i e => use _ (by omega))
      (by rw [l];omega) (by rwa [←cut])
    have live : 0<T := Nat.succ_pos _
    have q := ih w.length (by omega) (fun i => f (T+i)) w
      (fun i e => use _ (by omega)) (by
        intro x y z d k j
        apply h (v++x) y z (by rw [cut,d];simp only [List.append_assoc]) k
        rw [List.length_append,l,Nat.add_assoc T x.length y.length]
        exact j) rfl
    rw [cut,weight_add]
    change weight P v≤2*v.length+pool.length*(P.length+1) at p
    unfold T at l
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
