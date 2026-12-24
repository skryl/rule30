import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadSelect
import Rule30.BobbinLogicTailPrimeEpochSwitchStripWindow

/-! A word machine with no externally selected clock or instruction.
The prefix determines one of seven transitions. A forward step applies
a bounded number of sweeps and removes a known number of settled pairs.
The inverse needs neither the forward decision nor its duration. -/
namespace Rule30.WriteChain.Strip.Head

def next (w : Word) := (forward w (code w).1).drop (2*(code w).2)

def ready (w : Word) := !(atBit w 0 || atBit w 1)

def undo (z : Word) :=
  if ready (rewind z 2) then rewind z 2 else
  if ready (rewind z 3) then rewind z 3 else rewind z 4

variable {w z : Word}

theorem dropPad (n : Nat) (w : Word) : (pad n w).drop (2*n)=w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,pad];exact ih

theorem physical (h : Ready w) : next w=evolve w (code w).1 := by
  rw [next,extension,(first h).2.1,dropPad]

theorem returned (h : Ready w) : Ready (next w) := by rw [physical h];exact (first h).1

theorem size (h : Ready w) :
    (next w).length+2*(code w).2=w.length+(code w).1 := by
  rw [physical h,←(first h).2.1]
  exact width _ _

theorem recognized (w : Word) : ready w=true ↔ Ready w := by simp [ready,Ready]

theorem reversePrefix (h : Ready w) {m n : Nat} (l : m≤n) :
    rewind (evolve w n) m=evolve w (n-m) := by
  have e : evolve w n=evolve (evolve w (n-m)) m := by rw [←add,Nat.sub_add_cancel l]
  rw [e,roundTrip ((normalAt h).always _)]

theorem recovered (h : Ready w) : undo (next w)=w := by
  have b := duration w
  have m := (first h).2.2
  rw [physical h,undo]
  rcases (show (code w).1=2 ∨ (code w).1=3 ∨ (code w).1=4 by omega) with e|e|e
  · rw [e,roundTrip (normalAt h),if_pos ((recognized _).mpr h)]
  · have g := m 1 (by decide) (by omega)
    rw [e,reversePrefix h (by decide : 2≤3),if_neg (fun a => g ((recognized _).mp a)),
      roundTrip (normalAt h),if_pos ((recognized _).mpr h)]
  have g := m 2 (by decide) (by omega)
  have f := m 1 (by decide) (by omega)
  rw [e,reversePrefix h (by decide : 2≤4),if_neg (fun a => g ((recognized _).mp a)),
    reversePrefix h (by decide : 3≤4),if_neg (fun a => f ((recognized _).mp a)),
    roundTrip (normalAt h)]

theorem distinct (a : Ready w) (b : Ready z) (e : next w=next z) : w=z := by
  rw [←recovered a,←recovered b,e]

def pack (v : Word) := false::false::v

def rewrite (v : Word) := (next (pack v)).drop 2

def restore (v : Word) := (undo (pack v)).drop 2

theorem format (v : Word) : Ready (pack v) := ⟨rfl,rfl⟩

theorem packed (v : Word) : pack (rewrite v)=next (pack v) := by
  have g := returned (format v)
  rw [rewrite]
  cases e : next (pack v) with
  | nil =>
    have k : next (pack v)=next [] := e
    have a := distinct (format v) ⟨rfl,rfl⟩ k
    contradiction
  | cons x z =>
    rw [e] at g
    have l : x=false := g.1
    subst x
    cases z with
    | nil =>
      have k : next (pack v)=next [false] := e
      have a := distinct (format v) ⟨rfl,rfl⟩ k
      simp [pack] at a
    | cons y z =>
      have r : y=false := g.2
      subst y
      rfl

theorem restored (v : Word) : restore (rewrite v)=v := by
  rw [restore,packed,recovered (format v)]
  rfl

theorem lossless (v y : Word) (e : rewrite v=rewrite y) : v=y := by
  rw [←restored v,←restored y,e]

theorem delimiter {v : Word} (h : Final false v) : Final false (rewrite v) := by
  have p : Final true (pack v) := h
  change Final true (pack (rewrite v))
  rw [packed,physical (format _)]
  exact p.always _

end Rule30.WriteChain.Strip.Head
