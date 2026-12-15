import Rule30.ForwardLoomSparkPromise

/-! No regular separator, even on scales divisible by any
specified positive number. This applies to genuine tape exhaustion. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable {S : Type} (s : Count S) (step : S → Bool → S)

def flow (b : Bool) (x : S) (n : Nat) := (group b n).foldl step x

theorem append (b : Bool) (x : S) (i j : Nat) :
    flow step b x (i+j)=flow step b (flow step b x i) j := by
  rw [flow,join,List.foldl_append];rfl

include s in
theorem repeatable (b : Bool) (x : S) :
    ∃i p : Nat,0<p ∧ flow step b x i=flow step b x (i+p) := by
  apply Classical.byContradiction
  intro e
  suffices s.size+1≤s.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => s.index (flow step b x i))
    _ _ (fun i _ => s.below _)
  intro i j _ _ u
  have a := s.distinct _ _ u
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (e ⟨i,j-i,by omega,by rw [Nat.add_sub_of_le (by omega)];exact a⟩)
  · exact h
  exact False.elim (e ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le (by omega)];exact a.symm⟩)

include s in
theorem multiples (b : Bool) (x : S) :
    ∃k : Nat,0<k ∧ ∀r : Nat,0<r → flow step b x (k*r)=flow step b x k := by
  obtain ⟨i,p,h,e⟩ := repeatable s step b x
  have a (v : Nat) (l : i≤v) : flow step b x v=flow step b x (v+p) := by
    rw [show v+p=i+p+(v-i) by omega,append,←e,←append,Nat.add_sub_of_le l]
  let k := p*(i+1)
  have g (r : Nat) : flow step b x (k+p*r)=flow step b x k := by
    induction r with
    | zero => simp
    | succ r ih =>
      have : i<k := Nat.le_mul_of_pos_left _ h
      rw [Nat.mul_succ,←Nat.add_assoc,←a _ (by omega),ih]
  refine ⟨k,Nat.mul_pos h (by omega),?_⟩
  intro r l
  have q : k*r=k+p*((i+1)*(r-1)) := by
    rw [←Nat.mul_assoc]
    change k*r=k+k*(r-1)
    rw [Nat.mul_sub,Nat.mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right k l)]
  rw [q];exact g _

theorem read (n j : Nat) (x : S) :
    (input n j).foldl step x=flow step false (flow step true x (countU n j)) (countV n j) := by
  rw [input,tape,List.foldl_append];rfl

include s in
theorem collision (x : S) (d : Nat) (hd : 0<d) :
    ∃n : Nat,d∣n+1 ∧ (full n).foldl step x=(input n 0).foldl step x := by
  obtain ⟨k,hk,fx⟩ := multiples s step true x
  let y := flow step true x k
  obtain ⟨p,hp,fy⟩ := multiples s step false y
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
  rw [full,read,read,countU,countV,countU,countV,Nat.sub_add_cancel hm,
    Nat.sub_zero,Nat.add_zero,show 3*m+m=4*m by omega,show 3*m-m=2*m by omega,
    a 4 (by decide),a 3 (by decide),b 2 (by decide),b 3 (by decide)]

theorem nonregular {L : Word → Prop} (d : Nat) (hd : 0<d)
    (h : ∀ n,d∣n+1 → ∀j≤n+1,L (input n j) ↔ j=n+1) : ¬regular L := by
  rintro ⟨S,⟨s⟩,x,op,flag,r⟩
  obtain ⟨n,l,u⟩ := collision s op x d hd
  have f := (r (full n)).mpr ((h n l (n+1) (by omega)).mpr rfl)
  rw [u] at f
  have a := (h n l 0 (by omega)).mp ((r _).mp f)
  omega

end Rule30.ForwardLoom.Spark.Source
