import Rule30.TrackChimeFanInInput

namespace Rule30.TrackChime.FanIn
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (U bank S Room encode output sel train spread retries)

/-! A common pair of powers of four suffices for a given
number of contacts. The encoded input size is at most quadratic. -/

theorem close (n M : Nat) (p : 0<n) (q : n≤S M) :
    ∃m,n≤S m ∧ S m<4*n := by
  induction M with
  | zero => exact ⟨0,q,by have : S 0=1 := rfl;omega⟩
  | succ M ih =>
    by_cases t : n≤S M
    · exact ih t
    exact ⟨M+1,q,by rw [Rally.factor];omega⟩

theorem select (n : Nat) (p : 0<n) : ∃m,n≤S m ∧ S m<4*n :=
  close n n p (by have := Nat.lt_two_pow_self (n:=2*n);unfold S;omega)

theorem sized (n : Nat) : ∃m r,Size n m r ∧ S m<4*(548*n+561) ∧ S r<4*(3*n+1) := by
  obtain ⟨m,h,s⟩ := select (548*n+561) (by omega)
  obtain ⟨r,t,u⟩ := select (3*n+1) (by omega)
  exact ⟨m,r,⟨h,t⟩,s,u⟩

theorem bounded (m r : Nat) (v : Word) (h : Size v.length m r) :
    (input m r v).length≤24*(S m*S r)+1 := by
  have g : (output (marks v ++ command m r v)).length=S m*span (S r) v :=
    result_size m r v h
  rw [output,List.length_cons] at g
  have t : span (S r) v≤6*S r := by unfold span;have := h.enough;have := population v;omega
  have u := Nat.mul_le_mul_left (S m) t
  rw [Nat.mul_left_comm (S m) 6] at u
  have := (Rally.size (marks v ++ command m r v)).1
  rw [extent];omega

theorem quadratic (n : Nat) : ∃m r,Size n m r ∧
    ∀v : Word,v.length=n → (input m r v).length≤384*((548*n+561)*(3*n+1))+1 := by
  obtain ⟨m,r,h,s,t⟩ := sized n
  refine ⟨m,r,h,?_⟩
  intro v l
  have u := Nat.mul_le_mul (Nat.le_of_lt s) (Nat.le_of_lt t)
  rw [Nat.mul_mul_mul_comm 4 _ 4] at u
  have := bounded m r v (by rw [l];exact h)
  omega

theorem common (m : Nat) (v : Word) :
    prefixZeros (S m) (marks v)=
      S m-(output (Rally.sel (Rally.strip (List.replicate v.length .off)))).length := by
  have z := Rally.raised (retries v)
  rw [Rally.length_only,retries,List.length_map] at z
  rw [←retries,Rally.neutral] at z
  unfold Rally.mass at z
  rw [prefixZeros,marks,front,output,output,List.length_cons,List.length_cons,z]

theorem layout (m r : Nat) (v : Word) : command m r v=
    Z (S m-(output (Rally.sel (Rally.strip (List.replicate v.length .off)))).length) ++
    repeated (S m) v ++ Z (gap (S m) (S r) v.length) ++ [true] ++ Z (ending (S m) (S r)) := by
  rw [command,suffix,common]

theorem fixed_width (m r : Nat) (v w : Word) (l : v.length=w.length) :
    (input m r v).length=(input m r w).length := by
  rw [extent,extent,layout,layout]
  simp only [List.length_append,marks_length,repeated_size,l]

end Rule30.TrackChime.FanIn
