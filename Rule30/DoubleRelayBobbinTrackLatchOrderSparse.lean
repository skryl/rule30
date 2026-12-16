import Rule30.DoubleRelayBobbinTrackLatchOrderMissResult

/-! A queue's absolute right boundary in clock units never retreats.
A nonempty write advances it by at least a factor of eight and pays
between half the new boundary and that boundary plus a local delay. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

def mass {p : CTS.Program} (x : CTS.Config p) (u : Nat) :=
  u*2^(3*x.tape.length)

def W (P v : Word) (i : Nat) :=
  mass (iterateSource CTS.next (initial P v) i) (U P i)

def Pay (s t u d : Nat) := (s=t ∧ d≤24*u) ∨ (2*s≤t ∧ t≤2*d ∧ d≤t+24*u)

theorem append (v : Word) (s u d : Nat) (z : d≤24) :
    Pay s (s*2^(3*v.length)) u (u*d+s*Queue.body v) := by
  have c := Nat.mul_le_mul_left u z
  cases v with
  | nil => left;constructor <;> simp only [List.length_nil,Nat.mul_zero,Nat.pow_zero,Nat.mul_one,
      Queue.body,Nat.add_zero] <;> omega
  | cons b v =>
    have q := magnitude (b::v) v.length (by simp)
    rw [show 8^v.length=2^(3*v.length) by rw [Nat.pow_mul]] at q
    have r := Nat.mul_le_mul_left s q
    have t := Nat.mul_le_mul_left s (Nat.le_of_lt (Queue.bounded (b::v)))
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,←Nat.mul_assoc] at t
    rw [←Nat.mul_assoc s 4,Nat.mul_right_comm s 4] at r
    have m := Nat.le_mul_of_pos_right s (Nat.two_pow_pos (3*v.length))
    right
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,←Nat.mul_assoc]
    omega

theorem tick {p : CTS.Program} (x : CTS.Config p) (u : Nat) (l : Bool) (g : x.tape≠[]) :
    Pay (mass x u) (mass (CTS.next x) (u*8)) u (u*(factor x+extra l)) := by
  have d : extra l≤21 := by cases l <;> decide
  unfold mass factor CTS.next
  cases f : x.tape with
  | nil => contradiction
  | cons b w =>
    have e : u*2^(3*(b::w).length)=u*8*2^(3*w.length) := by
      rw [List.length_cons,Nat.mul_succ,Nat.pow_add,←Nat.mul_assoc,Nat.mul_right_comm]
    cases b
    · change Pay _ (u*8*2^(3*w.length)) u (u*(3+extra l))
      rw [e]
      exact .inl ⟨rfl,by have := Nat.mul_le_mul_left u (show 3+extra l≤24 by omega);omega⟩
    let v := p.rules x.phase
    change Pay _ (u*8*2^(3*(w++v).length)) u (u*((1+2^(3*(true::w).length)*Queue.body v)+extra l))
    rw [List.length_append,Nat.mul_add 3,Nat.pow_add,←Nat.mul_assoc (u*8),←e,
        Nat.add_right_comm 1,Nat.mul_add u,←Nat.mul_assoc u]
    exact append v _ u _ (by omega)

theorem step (h : Emitter P v H) (l : Bool) (j : Nat) :
    Pay (W P v j) (W P v (j+1)) (U P j) (T P v l (j+1)-T P v l j) := by
  have g : (iterateSource CTS.next (initial P v) j).tape≠[] := h.ongoing j
  change Pay _ _ _ (TrackClock.gap (Clock.trace P v l) j)
  rw [duration h,W,W,iter_next,U,scaled]
  exact tick _ _ _ g

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
