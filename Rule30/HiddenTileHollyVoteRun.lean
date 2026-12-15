import Rule30.HiddenTileHollyVoteCode

/-! Errors are applied only to the actual cell about to be written,
after the separate output tap has been read. There is no reset of the
background, packet or controller between turns. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Vote

def upset (x : Row) (b : Bool) : Row := Hub.replace x 1184 (x 1184 ^^ b)

def history (x : Row) (e : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 => run (upset (run (history x e n) 66987) (e (n+3))) 2550

def output (x : Row) (e : Nat → Bool) (n : Nat) := run (history x e n) 66977 1188

def Installed (x : Row) (f : Tape) (a : Bool) (e : Nat → Bool) :=
  Ready x (compiler f) 0 (slots f a e 0)

variable {x : Row} {f : Tape} {a : Bool} {e : Nat → Bool}

theorem Installed.ready (g : Installed x f a e) (h : Sparse e) (n : Nat) :
    Ready (history x e n) (compiler f) n (slots f a e n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have t := ih.round.write (record f a e (n+3))
    rw [history,upset,ih.round.pin,correct h]
    rw [slots,shift] at t
    exact t

theorem Installed.read (g : Installed x f a e) (h : Sparse e) (n : Nat) :
    output x e n=trace f a (n+3) :=
  (g.ready h n).round.early.trans (correct h f a n)

theorem Installed.received (g : Installed x f a e) (h : Sparse e) (n : Nat) :
    upset (run (history x e n) 66987) (e (n+3)) 1184=record f a e (n+3) := by
  rw [upset,Hub.replace,if_pos rfl,(g.ready h n).round.pin,correct h]
  rfl

theorem Installed.saved (g : Installed x f a e) (h : Sparse e) (n : Nat) :
    (!history x e n 4)=record f a e n ∧
    history x e n 6=record f a e (n+1) ∧ history x e n 7=record f a e (n+2) := by
  have w := Packet.cells (g.ready h n)
  have t := digits (record f a e n) (record f a e (n+1)) (record f a e (n+2))
  exact ⟨(congrArg Bool.not w.1).trans t.1,w.2.1.trans t.2.1,w.2.2.trans t.2.2⟩

theorem quiet (x : Row) (n : Nat) :
    history x (fun _ => false) n=orbit x n := by
  have u (z : Row) : upset z false=z := by
    funext j
    rw [upset,Hub.replace,Bool.xor_false]
    split
    · rename_i l; rw [l]
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history,ih,u,←run_add,orbit,orbit,Nat.mul_succ,←run_add]
    rfl

theorem noErrors : Sparse (fun _ => false) := fun _ => Or.inl ⟨rfl,rfl⟩

theorem physical (g : Installed x f a (fun _ => false)) (n : Nat) :
    run x (period*n+66977) 1188=trace f a (n+3) := by
  have h := g.read noErrors n
  rwa [output,quiet,orbit,←run_add] at h

end Rule30.HiddenTile.Holly.Home.Toggle.Vote
