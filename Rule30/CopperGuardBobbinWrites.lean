import Rule30.CopperGuardBobbinRewrite

/-!
Every supplied logical bit has five literal copies in its one
record group. Each of those copies, and each generated daughter,
is read and rewritten before the common hardware contact on
both the draining and the forever-live branches.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)

theorem handSize (w : Word) :
    (hand w).length=5*(front w.length+w.length) ∧
      (hand w).count true=5*w.count true := by
  rw [hand,size,List.length_append,many,List.count_append,
    List.count_eq_zero.mpr (noHigh _),zeros,List.length_replicate,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem fresh (w : Word) : renewal w<S w.length := by
  obtain ⟨a,b⟩ := space w
  unfold renewal offset2 cut S K
  omega

theorem renewed (w : Word) : tickAt w (renewal w)<T w.length := by
  obtain ⟨a,b⟩ := space w
  have h := fresh w
  have l : age (renewal w) (tape w (renewal w))<2^finish (N w.length) := by
    apply Nat.lt_of_lt_of_le (upper _ _)
    rw [contents,List.length_append,bornLength,printLength,(handSize w).2]
    have q := List.count_le_length (a:=true) (l:=w)
    apply Nat.pow_le_pow_right (by decide)
    unfold renewal offset2 cut finish K
    omega
  have z := absolute w (renewal w) (early w _ (by unfold S finish at *;omega))
  have f : stamp w (renewal w)<D w.length := by have := budget w.length;omega
  rw [T,Rail.date]
  exact Nat.mul_lt_mul_of_pos_left f (rig w.length).positive

def Delivered (w : Word) (i : Nat) (b : Bool) :=
  Rewritten w i b ∧
    tickAt w (5*(i+1))<tickAt w (offset2 w i) ∧
    tickAt w (offset2 w (i+1))<T w.length ∧
    ∀ t≤tickAt w (offset2 w (i+1)), edited w t=run (row w) t ∧
      ¬Watched.alarm.fires (run (row w) t)

theorem delivered (w u v : Word) (b : Bool) (e : hand w=u++b::v) :
    Delivered w u.length b := by
  have h := fresh w
  have a := space w
  have i : u.length+1≤(hand w).length := by
    rw [e,List.length_append,List.length_cons];omega
  have l : offset2 w (u.length+1)≤renewal w := by unfold renewal offset2;omega
  have q : tickAt w (offset2 w (u.length+1))<T w.length := by
    rcases Nat.eq_or_lt_of_le l with l|l
    · rw [l];exact renewed _
    exact Nat.lt_trans (earlier _ (early _ _ (by unfold S finish at *;omega)) l) (renewed _)
  have g : offset2 w u.length≤renewal w := by unfold renewal offset2;omega
  refine ⟨rewrite w u (v++reserve w.length) b (by rw [layout,e,List.append_assoc];rfl),
    earlier _ (early _ _ (by unfold S finish at *;omega)) (by unfold offset2 cut;omega),q,?_⟩
  intro t r
  have f : t<(rig w.length).socket.tick := Nat.lt_of_le_of_lt r q
  exact ⟨by rw [edited,Rail.edited,if_pos f];rfl,
    (rig w.length).silent (code w) _ (by rw [Rail.afterContact];omega)⟩

theorem group (w u v : Word) (b : Bool) (e : zeros (front w.length)++w=u++b::v)
    (j : Nat) (l : j<5) : Delivered w (5*u.length+j) b := by
  obtain ⟨a,z,p,g⟩ : ∃ a z : Word, a.length=j ∧ five b=a++b::z := by
    match j with
    | 0 => exact ⟨[],[b,b,b,b],rfl,rfl⟩
    | 1 => exact ⟨[b],[b,b,b],rfl,rfl⟩
    | 2 => exact ⟨[b,b],[b,b],rfl,rfl⟩
    | 3 => exact ⟨[b,b,b],[b],rfl,rfl⟩
    | 4 => exact ⟨[b,b,b,b],[],rfl,rfl⟩
    | _+5 => omega
  have f : hand w=(blocks u++a)++b::(z++blocks v) := by
    rw [hand,e,blocks,List.flatMap_append,List.flatMap_cons,g]
    simp only [blocks,List.append_assoc,List.cons_append]
  have r := delivered w _ _ b f
  rw [List.length_append,size,p] at r
  exact r

theorem payload (u v : Word) (b : Bool) (j : Nat) (l : j<5) :
    let w := u++b::v
    Delivered w (5*(front w.length+u.length)+j) b := by
  let w := u++b::v
  have r := group w (zeros (front w.length)++u) v b
    (by rw [List.append_assoc]) j l
  rw [List.length_append,zeros,List.length_replicate] at r
  exact r

end Rule30.Copper.GuardBobbin
