import Rule30.CompassFourAlarm

/-!
A single fixed physical column of the protected Compass counter.
In the zero run, each eight consecutive samples contain exactly
one zero. This holds independently of the unbounded growth to
the east of the locked word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single

def bit (x : Row) (t : Nat) := run x t 7

private def block (x : Nat) : Nat → Nat
  | 0 => x <<< 1
  | t+1 => Watched.tick (Watched.clock t) (block x t)

private theorem truncated (x t : Nat) (ht : t<4) :
    Watched.Match (block x t) (block (x%2^12) t) (13-t) := by
  induction t with
  | zero =>
    intro j hj
    cases j with
    | zero => simp [block,Nat.testBit_shiftLeft]
    | succ i => simp [block,Nat.testBit_shiftLeft,Watched.initial x 12 i (by omega)]
  | succ t ih =>
    have a := ih (by omega)
    rw [show 13-t=13-(t+1)+1 by omega] at a
    exact a.tick _

private theorem emit (x t : Nat) (ht : t<4) :
    run (Watched.row x) t=Watched.state t (block x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega)]
    apply Watched.one
    intro h
    rw [show t=0 by omega]
    simp [block,Nat.testBit_shiftLeft]

private theorem sound (x t : Nat) (ht : t<4) (h : Watched.Locked x) :
    run (Watched.row x) t 8=decide (t≠0 ∨ x%16≠5) := by
  have table : ∀ y∈Watched.zone, ∀ s : Fin 4,
      (block y s.val).testBit 7=decide (s.val≠0 ∨ y%16≠5) := by decide +kernel
  rw [emit x t ht,show (8:Int)=1+↑(7:Nat) by decide,Watched.right,
    truncated x t ht 7 (by omega)]
  have e := table _ h ⟨t,ht⟩
  simpa only [show (x%2^12)%16=x%16 by omega] using e

private theorem cycle (n : Nat) :
    Watched.word payload n%16=if n%2=0 then 2 else 5 := by
  induction n with
  | zero =>
    have h := locked.stable.1
    have q := sound payload 0 (by decide) locked
    rw [show run (Watched.row payload) 0 8=bit base 0 from (shifted 0 7).symm] at q
    have z : bit base 0=true := (ready 7).trans (by decide +kernel)
    rw [z] at q
    obtain e|e := h
    · exact e
    simp [e] at q
  | succ n ih =>
    rw [locked.alternates,ih]
    split <;> split <;> omega

/-- The physical trace is 11110111 repeated. -/
theorem baseline (t : Nat) : bit base t=decide (t%8≠4) := by
  have h := sound _ (t%4) (by omega) (locked.forever (t/4))
  rw [cycle] at h
  have e : bit base t=run (Watched.row (Watched.word payload (t/4))) (t%4) 8 := by
    rw [bit,shifted,show t=4*(t/4)+t%4 by omega,run_add,Watched.orbit (locked.live _)]
    rw [show (4*(t/4)+t%4)/4=t/4 by omega,
      show (4*(t/4)+t%4)%4=t%4 by omega]
    rfl
  rw [e,h]
  apply decide_eq_decide.mpr
  split <;> omega

theorem period (t : Nat) : bit base (t+8)=bit base t := by
  rw [baseline,baseline,show (t+8)%8=t%8 by omega]

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single
