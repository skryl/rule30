import Rule30.BobbinLogicReturnCyclerTwinBudget

/-! The active edge of the stopped cycle can be recovered exactly.
A take determines a trimmed word and an endpoint. The next push
fixes the shift of the complete word, so these two data recover
all six possible missing cells as well as the empty edge. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below)
open Turing (push)
set_option Elab.async false
set_option maxRecDepth 25000

def rewind (p : Digit) : Nat → Digit
  | 0 => p
  | n+1 => rewind (previous true p) n

theorem Gap.rewind {p q : Digit} {w : Tape} (g : Gap true p w q) :
    p=Front.rewind q w.length := by
  suffices ∀ n : Nat, ∀ q : Digit, ∀ w : Tape, Gap true p w q →
      w.length=n → p=Front.rewind q n from this _ _ _ g rfl
  intro n
  induction n with
  | zero =>
    intro q w h e
    rw [List.eq_nil_of_length_eq_zero e] at h
    cases h
    rfl
  | succ n ih =>
    intro q w h e
    obtain ⟨a,d,t,k⟩ := Action.split e
    rw [t] at h
    exact ih _ _ h.last.1 k

/-- Arguments are the endpoint of the trimmed head and its shift at zero. -/
def hidden (p q : Digit) : Nat :=
  if q=0 then 0 else if q=3 then 6 else
  match p.val with
  | 0 => 2
  | 1 => 4
  | 2 => 1
  | 3 => 3
  | _ => 5

theorem hiddenTable (k : Fin 7) (q : Digit)
    (j : (send q (ending 4 k.val)).write=0) :
    hidden (rewind 4 k.val) q=k.val := by
  decide +revert +kernel

def recover (s : State) : Tape :=
  let w := s.ones.reverse
  w++ending 4 (hidden s.write (send 0 w).write)

theorem recoverEdge {w : Tape} (l : trail true 4 w≤6) (d : (send 0 w).write=0) :
    recover (core true 4 w)=w := by
  obtain ⟨v,e,h⟩ := origin true 4 w
  have z := congrArg List.length e
  simp only [List.length_append,List.length_reverse] at z
  have a : v.length<7 := by unfold trail at l;omega
  rw [e,send.append] at d
  have i := hiddenTable ⟨v.length,a⟩ (send 0 (core true 4 w).ones.reverse).write
    (by rw [←h.spell];exact d)
  unfold recover
  dsimp only at i ⊢
  rw [h.rewind,i,←h.spell]
  exact e.symm

theorem charge {o : Op} {c : Control} (h : Paths true o 0 c) :
    (send 0 (profile c)).write=0 := by
  have u := h.1
  rw [startMarker,startEnter,act,act] at u
  exact (List.cons.inj (List.cons.inj u).2).1

variable {c v : Control} {signal b : Bool}

/-- Both possible writes have the same cursor path and multiplier. -/
theorem highLeft (h : Check true (push signal b 2) 2 c v)
    (g : endpoint v=4) (k : measure false v≤8) : trail true 4 (profile c)≤6 := by
  apply Nat.le_of_not_gt
  intro a
  obtain ⟨w,t⟩ := endBound (by omega : 7≤trail true 4 (profile c))
  have z : act (profile c) (beginAt signal 2)=endAt signal 2 :=
    (pushCut h (show 0<625 by decide) g).1
  have p : Drift.Sends (edgeIn++gain signal 2) (ending 4 7)
      (endAt signal 2) (Reel.ticks 0 625) :=
    by rw [splitEnd];exact edgeLeft.thenRun (multiply signal 2)
  have m := forceTail z t p (zeroGap _)
  rw [tickLength] at m
  have j := rangePush h (by decide) (show 0<625 by decide) g
  change span false 4 (below (profile c) (beginAt signal 2)) (below (back c 2)
    (endAt signal 2))=measure false v+(50+(Turing.digit b).val) at j
  unfold span at j
  omega

theorem reconstruct {s : Digit}
    (a : Check false (Turing.pop false) s v c)
    (b₀ : Check true (push signal b 0) 0 c v)
    (b₂ : Check true (push signal b 2) 2 c v)
    (k : measure false v≤8) :
    recover (tailOut s (profile v))=profile c := by
  rw [(see a).2,point b₀.1]
  exact recoverEdge (highLeft b₂ (point a.1) k) (charge b₀.1)

def seed (w : Tape) := (core false 4 w).ones.reverse

theorem seedForm (w : Tape) : w=seed w++Reel.ticks 0 (trail false 4 w) := by
  obtain ⟨v,e,h⟩ := origin false 4 w
  obtain ⟨a,b⟩ := passive h
  rw [a] at b
  have i := congrArg List.length e
  simp only [List.length_append,List.length_reverse] at i
  have j : trail false 4 w=v.length := by unfold trail;omega
  rw [j]
  exact e.trans (congrArg (List.append _) b)

def fromSeed (s : Digit) (w : Tape) := recover (tailOut s w)

theorem trimmed {s : Digit} (e : Legal s)
    (a : Check false (Turing.pop false) s v c)
    (b₀ : Check true (push signal b 0) 0 c v)
    (b₂ : Check true (push signal b 2) 2 c v)
    (k : measure false v≤8) :
    fromSeed s (seed (profile v))=profile c := by
  have q := (see a).1
  rw [seedForm (profile v)] at q
  have h := reconstruct a b₀ b₂ k
  conv at h => lhs;rw [seedForm (profile v)]
  rw [(appendZeros e (reflected q e) _).2] at h
  exact h

open Turing
variable {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}

theorem bothHeads (h : passes p u) (s : Fin 3) :
    let r : Digit := ⟨s.val,by omega⟩
    fromSeed r (seed (profile (u (.take none))))=profile (u (.head none (sense r))) := by
  have l := limited h
  let r : Digit := ⟨s.val,by omega⟩
  exact trimmed (s:=r) (signal:=true) (b:=sense r) (by unfold Legal;dsimp [r];omega)
    (h.1.2.2 s) (h.1.1 (sense r) 0) (h.1.1 (sense r) 2) (Nat.le_trans l.take l.total)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
