import Rule30.TwoRayLatch

/-!
Exact timing for a repeated configuration on any calibrated board.
A stationary source step waits one complete period of all record bits.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler Transit.Front
open Stored (room)
variable {s : Board} {m : Nat} {p : Table m} {c : State m}

theorem Calibrated.return_time (h : Calibrated s) (n t : Nat)
    (e : Agree n (s.after t).read s.read) : t%2^n=0 := by
  have a (k : Nat) : sample s.row 1 s.tap 0 0 k=(s.after k).read := by
    funext i
    rw [Board.read,h.stable]
    simp [sample,Board.after]
  have b : Agree n (sample s.row 1 s.tap 0 0 (t%2^n)) s.read := by
    intro j l
    have u := h.rays.periodic 0 0 (t%2^n) n (t/2^n) j l
    rw [Nat.mod_add_div,a] at u
    exact u.symm.trans (e _ l)
  have d : Agree n (sample s.row 1 s.tap 0 0 0) s.read := by
    rw [a]
    intro j _
    rw [Board.read,h.stable,Board.after]
    simp [origin,Board.read]
  exact (h.rays.unique (Nat.mod_lt t (Nat.two_pow_pos n)) b).symm.trans
    (h.rays.unique (Nat.two_pow_pos n) d)

theorem Ready.period (h : Ready s p c) (a : step p c=c) : s.delay=2^room c := by
  have l := h.cost
  rw [a] at l
  have g := h.advance
  rw [a] at g
  have d : s.delay%2^room c=0 :=
    h.return_time _ _ (fun i b => (g.record i b).trans (h.record i b).symm)
  have m : 4≤room c := by unfold Stored.room size;omega
  have b : 16≤2^room c := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) m
  have l₁ : 2^room c≤s.delay := by
    apply Classical.byContradiction
    intro q
    rw [Nat.mod_eq_of_lt (by omega)] at d
    omega
  obtain ⟨u,e⟩ : ∃ u, s.delay=u+2^room c := ⟨s.delay-2^room c,by omega⟩
  rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at d
  omega

theorem Ready.repeat (h : Ready s p c) (a : step p c=c) (n : Nat) :
    s.clock n=n*2^room c := by
  induction n generalizing s with
  | zero => simp [Board.clock]
  | succ n ih =>
    have b := h.advance
    rw [a] at b
    rw [Board.clock,h.period a,ih b,Nat.succ_mul,Nat.add_comm]

theorem Latch.clock (y n : Nat) : (initial 0 y).clock n=n*2^(21+2*y) := by
  have h : Ready (initial 0 y) table (active 0 y) := start _ _
  rw [h.repeat rfl]
  congr 2
  simp only [room,active,size,show ROM.length 1=12 by rfl,Nat.zero_max]
  omega

end Rule30.Two.Ray.Field
