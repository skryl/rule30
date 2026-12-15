import Rule30.HiddenTileHollyVoteRun

/-! Program compilation with no lookahead in the input encoding.
A periodic or ultimately periodic instruction stream uses one fixed
pair of backgrounds. Both initial bits and all fault schedules share it. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Vote

def startTape (f : Tape) : Tape := fun k => if k<2 then id else f (k-2)

def seed (a : Bool) (e : Nat → Bool) := [a ^^ e 0,a ^^ e 1,a ^^ e 2]

theorem startTrace (f : Tape) (a : Bool) (n : Nat) :
    trace (startTape f) a (n+2)=trace f a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,trace,ih,trace,startTape,if_neg (by omega),Nat.add_sub_cancel]

theorem startRepeats {f : Tape} {k p : Nat} (a : 0<p) (h : ∀n,k≤n → f (n+p)=f n) :
    Repeats (compiler (startTape f)) (k+2) p := by
  apply repeats a
  intro n l
  rw [startTape,startTape,if_neg (by omega),if_neg (by omega),
    show n+p-2=n-2+p by omega,h _ (by omega)]

def Output (x : Row) (f : Tape) (a : Bool) (e : Nat → Bool) :=
  ∀n,output x e n=trace f a (n+1)

theorem protectedRead {x : Row} {f : Tape} {a : Bool} {e : Nat → Bool}
    (g : Installed x (startTape f) a e) (h : Sparse e) : Output x f a e :=
  fun n => (g.read h n).trans (startTrace _ _ (n+1))

theorem fixed {f : Tape} {k p : Nat} (l : 0<p) (h : ∀n,k≤n → f (n+p)=f n) :
    ∃ b : Encoding, ∀ a : Bool,
      (∀ e, Sparse e → Output (b.row (seed a e)) f a e) ∧
      (∀ n,run (b.row [a,a,a]) (period*n+66977) 1188=trace f a (n+1)) := by
  obtain ⟨b,w⟩ := periodic (startRepeats l h)
  refine ⟨b,fun a => ?_⟩
  have g (e : Nat → Bool) : Installed (b.row (seed a e)) (startTape f) a e := w _
  refine ⟨fun e => protectedRead (g e),fun n => ?_⟩
  have z := physical (g (fun _ => false)) n
  rw [seed,Bool.xor_false] at z
  exact z.trans (startTrace _ _ (n+1))

theorem general (f : Tape) (a : Bool) (e : Nat → Bool) (h : Sparse e) :
    Output (pack (deck (compiler (startTape f)) 0) (Queue.input (seed a e))) f a e :=
  protectedRead (initial _ _) h

end Rule30.HiddenTile.Holly.Home.Toggle.Vote
