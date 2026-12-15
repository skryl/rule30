import Rule30.HiddenTileHollyVoteMachine

/-! The entire eastern exterior can be changed anew at every return.
These changes can coexist with the errors at the write site. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Vote

/-- A run with no constraints on the eastern cells at the turn boundary. -/
def Disturbed (z : Nat → Row) (e : Nat → Bool) :=
  ∀ n j, j<11 → z (n+1) j=run (upset (run (z n) 66987) (e (n+3))) 2550 j

variable {z : Nat → Row} {f : Tape} {a : Bool} {e : Nat → Bool}

theorem transfer {x y : Row} {p : Program} {n : Nat} {i : Value}
    (h : Ready x p n i) (b : ∀j,j<11 → y j=x j) : Ready y p n i := by
  refine ⟨fun j l => (b _ (by omega)).trans (h.base j l),fun j l => ?_⟩
  have w : width (entry i) ≤ 11 := (by decide : ∀i : Value,width (entry i) ≤ 11) i
  rw [b _ (by omega)]
  exact h.word j l

theorem Disturbed.ready (d : Disturbed z e) (g : Installed (z 0) f a e)
    (h : Sparse e) (n : Nat) :
    Ready (z n) (compiler f) n (slots f a e n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    apply transfer _ (d n)
    have t := ih.round.write (record f a e (n+3))
    rw [upset,ih.round.pin,correct h]
    rw [slots,shift] at t
    exact t

theorem Disturbed.read (d : Disturbed z e) (g : Installed (z 0) (startTape f) a e)
    (h : Sparse e) (n : Nat) : run (z n) 66977 1188=trace f a (n+1) :=
  (d.ready g h n).round.early.trans ((correct h _ _ n).trans (startTrace _ _ (n+1)))

end Rule30.HiddenTile.Holly.Home.Toggle.Vote
