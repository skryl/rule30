import Rule30.ForwardLoomCadenceDates

/-! The exponential family still has no regular separator,
even on any prescribed positive multiple of the scale. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (flow multiples countU tape group token)

variable {S : Type} (c : Count S) (step : S → Bool → S)

def use4 (x : S) (b : Bool) :=
  (intro4 (if b then left 0 else right 0)).foldl step x

theorem advance (x : S) (k : Nat) :
    (pad (names k 0)).foldl step x=flow (use4 step) true x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [names,pad,pad,List.foldl_append,List.foldl_append,show 0/32=0 from rfl,ih,flow,flow,group.eq_2,List.foldl_append]
    rfl

theorem readTail (x : S) (n j : Nat) :
    (tail n j).foldl step x=flow step false (flow step true x (countU n j)) (2*(n+1)-j) := by
  rw [tail,tape,List.foldl_append];rfl

include c in
theorem collideTail (x : S) (d : Nat) (hd : 0<d) :
    ∃n : Nat,d∣n+1 ∧ (tail n (n+1)).foldl step x=(tail n 0).foldl step x := by
  obtain ⟨k,hk,fx⟩ := multiples c step true x
  let y := flow step true x k
  obtain ⟨p,hp,fy⟩ := multiples c step false y
  let m := k*p*d
  have hm : 0<m := Nat.mul_pos (Nat.mul_pos hk hp) hd
  have a (z : Nat) (l : 0<z) : flow step true x (z*m)=y := by
    have g := fx (p*d*z) (Nat.mul_pos (Nat.mul_pos hp hd) l)
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ z] at g
    exact g
  have b (z : Nat) (l : 0<z) : flow step false y (z*m)=flow step false y p := by
    have g := fy (k*d*z) (Nat.mul_pos (Nat.mul_pos hk hd) l)
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ z,Nat.mul_comm p k] at g
    exact g
  refine ⟨m-1,by rw [Nat.sub_add_cancel hm];exact Nat.dvd_mul_left _ _,?_⟩
  rw [readTail,readTail,countU,countU,Nat.sub_add_cancel hm,Nat.sub_zero,Nat.add_zero,
    show 3*m+m=4*m by omega,show 2*m-m=1*m by omega,
    a 4 (by decide),a 3 (by decide),b 1 (by decide),b 2 (by decide)]

include c in
theorem collision (x : S) (d : Nat) (hd : 0<d) :
    ∃n : Nat,d∣n+1 ∧ (full n (names (n+1) 0)).foldl step x=
      (input n 0 (names (n+1) 0)).foldl step x := by
  obtain ⟨k,hk,f⟩ := multiples c (use4 step) true x
  let y := flow (use4 step) true x k
  obtain ⟨n,l,g⟩ := collideTail c step y (k*d) (Nat.mul_pos hk hd)
  obtain ⟨r,e⟩ := Nat.dvd_trans (Nat.dvd_mul_right k d) l
  have h : 0<r := Nat.pos_of_ne_zero (by intro a;rw [a,Nat.mul_zero] at e;omega)
  have a : flow (use4 step) true x (n+1)=y := by rw [e];exact f r h
  refine ⟨n,Nat.dvd_trans (Nat.dvd_mul_left _ _) l,?_⟩
  rw [full,input,input,List.foldl_append,List.foldl_append,advance,a];exact g

theorem nonregular {L : Word → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀s,valid n s → ∀j≤n+1,L (input n j s) ↔ j=n+1) :
    ¬regular L := by
  rintro ⟨S,⟨s⟩,x,op,flag,r⟩
  obtain ⟨n,l,u⟩ := collision s op x d hd
  have b := h n l _ (named n 0)
  have f := (r (full n (names (n+1) 0))).mpr ((b (n+1) (by omega)).mpr rfl)
  rw [u] at f
  have a := (b 0 (by omega)).mp ((r _).mp f)
  omega

theorem hard : ¬regular detects :=
  nonregular _ (by decide : 0<1) (fun n _ _ h _ => listens n h)

end Rule30.ForwardLoom.Cadence
