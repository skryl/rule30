import Rule30.TrackQuorumDuetSpread

/-! Every recurring 11 requires occupied sites at asymptotic
separation 2t across adjacent frames. No bounded-width signal
carried by a unit-speed path can pass this control. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {p : CTS.Program} (f : Family p) {D : Nat → Row}

theorem extremes (c : Ceiling p D) (n : Nat) {u : Nat}
    (l : (panel p).P*2^(5*n+1)≤u) (g : occ f D u) :
    site f u≤ -(u:Int) ∧ 2^(n+1)*(↑(u+1)-site f (u+1))≤(↑(u+1):Int) := by
  have d := aligned f c g
  have e := (band f d.1).2
  rw [←d.2] at e
  have h : n≤(tag p (u+1)).length := by
    by_cases h : n≤(tag p (u+1)).length
    · exact h
    have b := Nat.mul_le_mul_left (panel p).P (Nat.pow_le_pow_right (by decide : 0<2)
      (show 5*(tag p (u+1)).length+1≤5*n+1 by omega))
    omega
  have y : (2:Int)^(n+1)≤2^((tag p (u+1)).length+1) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ h))
  refine ⟨left f c g,?_⟩
  by_cases t : 0≤↑(u+1)-site f (u+1)
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right y t) (right f d)
  have a := Int.mul_le_mul_of_nonneg_left
    (show ↑(u+1)-site f (u+1)≤0 by omega) (show 0≤(2:Int)^(n+1) from Int.pow_nonneg (by decide))
  rw [Int.mul_zero] at a
  omega

theorem narrow (c : Ceiling p D) (b : Nat)
    (h : ∀u i j,D u i=true → D (u+1) j=true → j-i≤(b:Int)) {u : Nat}
    (g : occ f D u) : 3*u<2*b := by
  have := h _ _ _ g.1 g.2
  have := spread f c g
  omega

def carried (x : Row) (s : Nat → Int) (u : Nat) (i : Int) := x (i-s u)

theorem outside (p : CTS.Program) (w : Word) (i : Int) (a : row p w i=true) :
    Queue.start p w≤i ∧ i≤Queue.stop p := by
  have h : ¬(i<Queue.start p w ∨ Queue.stop p<i) := by
    intro g
    rw [row,Queue.encoded,Queue.outside _ _ _ g] at a
    contradiction
  omega

theorem control (w : Word) (s : Nat → Int) (l : ∀u,s u≤(u:Int))
    (a : ∀u,s (u+1)≤s u+1) {u : Nat} (g : occ f (carried (row p w) s) u) :
    3*u<2*(Queue.stop p-Queue.start p w+1).toNat := by
  apply narrow f _ _ _ g
  · intro t i b
    have h := (outside p w _ b).2
    have := l t
    omega
  intro t i j x y
  have h := (outside p w _ x).1
  have b := (outside p w _ y).2
  have := a t
  omega

theorem shifts (w : Word) {u : Nat} (l : 2*(Queue.stop p-Queue.start p w+1).toNat≤3*u) :
    ¬occ f (fun t i => row p w (i-t)) u ∧
    ¬occ f (fun _ i => row p w i) u ∧
    ¬occ f (fun t i => row p w (i+t)) u := by
  refine ⟨fun h => Nat.not_lt_of_ge l (control f w (fun t => t) (by intro;dsimp only;omega)
    (by intro;dsimp only;omega) h),?_,?_⟩
  · intro h
    apply Nat.not_lt_of_ge l
    apply control f w (fun _ => 0) (by intro;dsimp only;omega) (by intro;dsimp only;omega)
    simpa only [occ,carried,Int.sub_zero] using h
  intro h
  apply Nat.not_lt_of_ge l
  apply control f w (fun t => -t) (by intro;dsimp only;omega) (by intro;dsimp only;omega)
  simpa only [occ,carried,Int.sub_neg] using h

open DoubleRelay.Bobbin

/-- The same unshifted input and same two addresses at a genuine
report. Pure right shift, identity and pure left shift all miss it. -/
theorem contrast (M : Two.CM.Table) (s : Two.CM.State) (cut : Nat)
    (h : Two.CM.Terminates M s) :
    let x := Track.Twin.Fixed.row (Two.CM.program M) (Two.CM.start M s)
    let g := family Universal.program Universal.entry
    ∃u,cut<u ∧ double x u ∧ ¬occ g (fun t i => x (i-t)) u ∧
      ¬occ g (fun _ i => x i) u ∧ ¬occ g (fun t i => x (i+t)) u := by
  let p := Track.Twin.Fixed.program
  let w := Track.Twin.Fixed.seed (Two.CM.program M) (Two.CM.start M s)
  let b := (Queue.stop p-Queue.start p w+1).toNat
  obtain ⟨u,l,e⟩ := (cm2 M s (cut+2*b)).mpr h
  have t : 2*b≤3*u := by omega
  exact ⟨u,by omega,e,shifts (family Universal.program Universal.entry) w t⟩

end Rule30.TrackQuorum.Duet
