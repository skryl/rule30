import Rule30.CopperUnisonPattern

/-! A dyadic separation of initial ages forces a common late contact of prescribed polarity. Bisection calibrates a fixed reference tap prior to installation. -/
namespace Rule30.Copper.Unison
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

/-- Evaluate just one midpoint at each level, with an a priori bound on the depth. -/
def bisect (f : Nat → Bool) (d : Nat) : Nat → Nat → Nat
  | 0,t => t
  | s+1,t =>
      let h := t+d*2^s
      if f h then bisect f d s t else bisect f d s h

theorem splitRise (f : Nat → Bool) (d : Nat) (s t : Nat)
    (a : f t=false) (b : f (t+d*2^s)=true) :
    let x := bisect f d s t
    t≤x ∧ x+d≤t+d*2^s ∧ f x=false ∧ f (x+d)=true := by
  induction s generalizing t with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at b
    rw [bisect,Nat.pow_zero,Nat.mul_one]
    exact ⟨Nat.le_refl _,Nat.le_refl _,a,b⟩
  | succ s ih =>
    have y : d*2^(s+1)=d*2^s+d*2^s := by rw [Nat.pow_succ,←Nat.mul_assoc];omega
    rw [y,←Nat.add_assoc] at b
    rw [bisect,y]
    dsimp only
    split
    · rename_i h
      obtain ⟨e,g,j,k⟩ := ih t a h
      exact ⟨e,by omega,j,k⟩
    rename_i h
    obtain ⟨e,g,j,k⟩ := ih _ (Bool.eq_false_iff.mpr h) b
    exact ⟨by omega,by omega,j,k⟩

/-- The oscillating tap is calibrated on a reference clock only.
The mounted receiver and the two branches have not yet been installed. -/
def measure (q : Socket) (u : Word) (t : Nat) :=
  q.clock.row (q.entry u+t) q.ray

theorem sign (q : Socket) (u : Word) (t : Nat) {b : Bool} {v : Word}
    (z : age 0 u+t=age q.command (b::v)) :
    measure q u t=b := by
  rw [measure,Socket.entry,Nat.add_assoc,z,GuardMarch.phase,←Nat.add_assoc,Socket.ray,
    q.clock.stride,Socket.bias,GuardBank.adjusted _ _ _ (Nat.lt_succ_self _)]
  cases b <;> simp [Bool.toNat] <;> omega

theorem edge (q : Socket) (u v : Word) (d s t : Nat)
    (a : age 0 v=age 0 u+d) (g : d*2^s=2^(q.command+1)) (h : measure q u t=false) :
    let x := bisect (measure q u) d s t
    t≤x ∧ x+d≤t+2^(q.command+1) ∧ measure q u x=false ∧ measure q v x=true := by
  have b : measure q u (t+d*2^s)=true := by
    have f := (q.clock.front (q.entry u+t) (q.command+1)).1
    rw [measure,g,←Nat.add_assoc,Socket.ray,Bool.eq_not_of_ne f]
    rw [measure,Socket.ray] at h
    rw [h]
    rfl
  obtain ⟨l,r,e,j⟩ := splitRise _ d s t h b
  refine ⟨l,by rw [g] at r;exact r,e,?_⟩
  have shift (i : Nat) : measure q v i=measure q u (i+d) := by
    rw [measure,measure,Socket.entry,Socket.entry,a,
      show q.bias+(age 0 u+d)+i=q.bias+age 0 u+(i+d) by omega]
  rw [shift]
  exact j

end Rule30.Copper.Unison
