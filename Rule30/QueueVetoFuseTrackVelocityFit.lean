import Rule30.QueueVetoFuseTrackVelocityScan
import Rule30.QueueVetoFuseTrackVelocityBack

/-! The certificate covers every possible first disagreement,
including every continuation through the next 52 cells. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false
open Center.Reverse (word)

variable {x : Row} {a q : Int} {y : Record} {k p z : Nat}

theorem locate (h : k<143*2^52) :
    ∃ i,i<size ∧ lower (node i)≤k ∧ k<upper (node i) := by
  have hit (n : Nat) (l : n≤size) (u : k<boundary n) :
      ∃ i,i<size ∧ lower (node i)≤k ∧ k<upper (node i) := by
    induction n with
    | zero => rw [certifiedStart] at u;omega
    | succ n ih =>
      have e : n<size := by omega
      by_cases v : k<boundary n
      · exact ih (by omega) v
      rw [boundary,if_pos e] at v
      exact ⟨n,e,by omega,by rwa [(closed e).2.1]⟩
  exact hit size (by omega) (by rw [boundary,if_neg (by omega : ¬ size<size)];exact h)

theorem split (v : Valid y) (l : z<2^52) (u : lower y≤p*2^52+z)
    (w : p*2^52+z<upper y) :
    y.p=p ∧ z/2^(53-y.n)=y.u%2^(y.n-1) := by
  have a := v.2.1
  have b := v.2.2.1
  let m := y.u%2^(y.n-1)
  let n := 2^(53-y.n)
  have t : 0<n := Nat.two_pow_pos _
  have e : m+1≤2^(y.n-1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have g := Nat.mul_le_mul_right n e
  rw [Nat.add_mul,Nat.one_mul] at g
  have d : 2^(y.n-1)*n=2^52 := by
    rw [show n=2^(53-y.n) from rfl,←Nat.pow_add,show y.n-1+(53-y.n)=52 by omega]
  rw [d] at g
  change y.p*2^52+m*n≤p*2^52+z at u
  change p*2^52+z<y.p*2^52+m*n+n at w
  have r : y.p=p := by omega
  refine ⟨r,Nat.le_antisymm ?_ ?_⟩
  · change z/n≤m
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul t,Nat.succ_mul]
    omega
  change m≤z/n
  rw [Nat.le_div_iff_mul_le t]
  omega

theorem recover (v : Valid y) (h : History.Spot x q a)
    (r : (↑y.p:Int)=(q+a)%143)
    (e : word (fun i => x (a+52-i)) 0 52/2^(53-y.n)=y.u%2^(y.n-1)) :
    Fits x a y := by
  have b := v.2.1
  have c := v.2.2.1
  refine ⟨h.1.phase (by omega),?_⟩
  intro j l
  by_cases u : j=y.n-1
  · rw [u,show a+↑y.n-1-↑(y.n-1:Nat)=a by omega]
    have w : x a≠bit y.p := by rw [same (i:=y.p) (j:=q+a) (by omega)];exact h.2
    exact (show ∀ s t r : Bool,s≠r → t≠r → s=t by decide) _ _ _ w v.2.2.2.2.1
  rw [←Nat.shiftRight_eq_div_pow] at e
  have g := congrArg (fun n : Nat => n.testBit j) e
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<y.n-1),Bool.true_and,
    Nat.testBit_shiftRight,Center.word_bit _ _ (by omega)] at g
  rw [←g];congr 1;omega

theorem obtainFit (h : History.Spot x q a) :
    ∃ i,i<size ∧ Fits x a (node i) := by
  let p := ((q+a)%143).toNat
  let z := word (fun i => x (a+52-i)) 0 52
  have l : z<2^52 := Center.Reverse.short ..
  have w : (↑p:Int)=(q+a)%143 := by unfold p;omega
  obtain ⟨i,e,u,v⟩ := locate (k:=p*2^52+z) (by omega)
  obtain ⟨r,g⟩ := split (closed e).1 l u v
  exact ⟨i,e,recover (closed e).1 h (by omega) g⟩

end Rule30.QueueVeto.FuseTrack.Velocity
