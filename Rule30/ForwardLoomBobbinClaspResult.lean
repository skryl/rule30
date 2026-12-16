import Rule30.ForwardLoomBobbinClaspFlow

/-! Four sweeps with arbitrary flanks are possible. A fifth
prescribed sweep is impossible for a reserve reproducing itself
as a contiguous subword, regardless of either flank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clasp
open Action (act below)
open Spool (pulse high)
set_option Elab.async false

variable {w x y : Tape}

theorem shape (e : below w pulse=x++w++y) (a : act w pulse=high) :
    ((send 4 x).write=0 ∨ (send 4 x).write=2) ∧ (send 4 y).write=2 := by
  have h := join e 0
  change grade (act w pulse,y)≤capacity x at h
  rw [a,grade,capacity,Exact.sendFast.eq] at h
  split at h
  · rw [show tag (high,y).1=2 by rfl] at h
    split at h <;> omega
  have f : ∀p q : Digit, (if q == 2 then 1 else 2)≤(if p == 0 || p == 2 then 1 else 0) →
      (p=0 ∨ p=2) ∧ q=2 := by decide
  exact f _ _ h

theorem after (e : below w pulse=x++w++y) (a : act w pulse=high) :
    (send 4 (below w pulse)).write=3 ∨ (send 4 (below w pulse)).write=0 := by
  obtain ⟨f,g⟩ := shape e a
  have h : (send 4 w).write=4 := (List.cons.inj a).1
  have d : ∀p q r : Digit, (p=0 ∨ p=2) → 4+q=4 → 4+r=2 →
      p+q+r=3 ∨ p+q+r=0 := by decide
  rw [Action.translate] at h g
  rw [e,Wrap.write_append,Wrap.write_append,Action.translate w,Action.translate y]
  exact d _ _ _ f h g

/-- No restrictions on either flank, the input length, or the
internal action of the reserve. -/
theorem fifth (e : below w pulse=x++w++y) : act w (pulse++[4])≠high++[4] := by
  intro h
  rw [Action.extend] at h
  obtain ⟨a,b⟩ := List.append_inj h (by rw [Action.length];rfl)
  have f : (send 4 (below w pulse)).write=4 := (List.cons.inj b).1
  have g := after e a
  rw [f] at g
  exact (show ¬((4 : Digit)=3 ∨ (4 : Digit)=0) by decide) g

theorem reserve (e : below w pulse=x++w++y) : act w (Spool.train 2)≠Spool.link 2 := by
  intro a
  have f : Spool.train 2=(pulse++[4])++[3,4,3] := rfl
  have g : Spool.link 2=(high++[4])++[4,4,4] := rfl
  rw [f,g,Action.extend] at a
  exact fifth e (List.append_inj_left a (by rw [Action.length];rfl))

/-- In the actual Spool trajectory the two operands and the core
perform a complete round. The fifth cursor is forced even though
the reserve itself is still present. -/
theorem actual {u v : Tape} (l : Spool.safe false u) (r : Spool.safe true v)
    (e : below w pulse=x++w++y) (a : act w pulse=high) :
    turns (Spool.entry u v w) 4=Spool.entry (Spool.west u) (Spool.east v) (x++w++y) ∧
    ((turns (Spool.entry u v w) 5).write=3 ∨ (turns (Spool.entry u v w) 5).write=0) := by
  have b : Spool.Ready w 1 := by
    simpa [Spool.Ready,Spool.train,Spool.link,Action.rep] using a
  have c : turns (Spool.entry u v w) 4=
      Spool.entry (Spool.west u) (Spool.east v) (below w pulse) := by
    simpa [Spool.view,Spool.train,Action.rep,Spool.westAt,Spool.eastAt] using
      b.run l r (Nat.le_refl 1)
  have f : (send 4 (Spool.span (Spool.west u) (Spool.east v))).write=4 :=
    (List.cons.inj (Spool.renew (Spool.westSafe l) (Spool.eastSafe r)).1).1
  refine ⟨by rw [c,e],?_⟩
  rw [show turns (Spool.entry u v w) 5=turns (turns (Spool.entry u v w) 4) 1 from
    turns.add _ 4 1,c]
  let z := Spool.span (Spool.west u) (Spool.east v)
  change (send 4 (z++below w pulse)).write=3 ∨ (send 4 (z++below w pulse)).write=0
  rw [Wrap.write_append,show (send 4 z).write=4 from f]
  exact after e a

end Rule30.ForwardLoom.Bobbin.Fifo.Clasp
