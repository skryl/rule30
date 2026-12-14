import Rule30.Crossing.Passage

/-!
When the first low input is true, a computed bit selects the target of
the following round. Its two destinations both start at true. Exactly
one of the two falls to false. Changing only one intermediate cell in
a diagnostic copy swaps the two destinations.
-/
namespace Rule30.PhaseReader.Memory.Route.Switch
open Packet Plan.Packed Routing Strip

def selectedSite (u : Bool) : Int := if u then 0 else 4
def payload (v a b c : Bool) := v ^^ a ^^ b ^^ c

variable {x : Row} {s : Pair} {u v : Bool}

theorem Frame.cells (h : Frame x (u,v)) : x 0 = u ∧ x 4 = v :=
  ⟨h.2.cells.1,h.2.cells.2.2.2.2.1⟩

theorem Frame.early (h : Frame x (u,v)) :
    run x 1 5 = !v ∧ run x 2 4 = !v ∧ run x 3 3 = (u ^^ v) := by
  have p := h.2.writes false false false
  have eq (z : Row) (j : Int) : tap z j false = z := by funext i;simp [tap]
  simp only [result,read,receive,send,eq,← combine,Bool.xor_false] at p
  exact ⟨p.1,p.2.1,p.2.2.1⟩

/-- Every delivery writes one addressed value and leaves the other
preloaded cell true. The next read recovers that payload three ticks later. -/
theorem history (h : Frame x (u,v)) (a b c : Bool) (m : Nat) :
    let p := payload v a b c
    let y := stage (deliver x a b c) (3*m)
    Frame y (gate (u,v) a b c) ∧
    y (selectedSite u) = !p ∧ y (4-selectedSite u) = true ∧
    run y 3 3 = p := by
  have h' := (h.move a b c).all (3*m)
  rw [image] at h'
  have eq : gate (u,v) a b c =
      if u then (!payload v a b c,true) else (true,!payload v a b c) := by
    cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> decide
  refine ⟨h',?_⟩
  rw [eq] at h'
  cases u
  · exact ⟨h'.cells.2,h'.cells.1,h'.early.2.2.trans (by simp)⟩
  · exact ⟨h'.cells.1,h'.cells.2,h'.early.2.2.trans (by simp)⟩

/-- A diagnostic can be applied to any one of three consecutive
intermediates. Their parity decides which cell receives the next zero. -/
theorem branch (h : Frame x (true,v)) (a b c : Bool) (m : Nat) :
    let p := payload v a b c
    let y := stage (deliver x a b c) (3*m)
    Frame y (!p,true) ∧ run y 3 3 = p ∧
    bank (atSite (front y 5) (-42)) true true ∧
    Frame (block.turn y) (p,!p) := by
  have h' := history h a b c m
  have eq : gate (true,v) a b c = (!payload v a b c,true) := by
    cases v <;> cases a <;> cases b <;> cases c <;> decide
  rw [eq] at h'
  exact ⟨h'.1,h'.2.2.2,h'.1.supply,by
    have q := h'.1.step
    rw [table] at q
    simpa using q⟩

theorem physical (h : Frame x (u,v)) :
    run x 1 5 = !v ∧ run x 2 4 = !v ∧ run x 3 3 = (u ^^ v) ∧
    run x 5 (-37) = true ∧ run x 5 (-33) = true ∧
    run x 28 (-14) = !(u && v) ∧ run x 28 (-10) = (u || !v) ∧
    run x 31 (-11) = v := by
  have p := h.step
  rw [table] at p
  have s := h.supply.cells
  have q := (history h false false false 0).2.2.2
  rw [stage_zero,ordinary,Connect.turn_eq] at q
  have r : run (atSite (front x 28) (-42)) 3 3 = run x 31 (-11) := by
    change front (atSite (front x 28) (-42)) 3 0 = _
    rw [Connect.local_eq,← combine]
    rfl
  change run (atSite (front x 28) (-42)) 3 3 = _ at q
  rw [r] at q
  exact ⟨h.early.1,h.early.2.1,h.early.2.2,s.1,s.2.2.2.2.1,
    p.cells.1,p.cells.2,by simpa [payload] using q⟩

/-- At the second stage the received bit decides *which* fresh
preloaded cell is cleared. Both alternatives are ordinary orbits. -/
theorem physical_choice (v : Bool) (m : Nat) :
    let x := seed true v
    let t := 84*m
    let i := -42*(m:Int)
    run x (t+31) (i-11) = v ∧
    run x (t+33) (i-51) = true ∧ run x (t+33) (i-47) = true ∧
    run x (t+56) (i-28) = v ∧ run x (t+56) (i-24) = !v := by
  have b := branch (init true v) false false false m
  simp only [payload,Bool.xor_false,ordinary] at b
  obtain ⟨_,a,q,r⟩ := b
  have p := q.cells
  have z := r.cells
  let x := seed true v
  have eq : stage (block.turn x) (3*m) = atSite (front x (84*m+28)) (-126*m-42) := by
    rw [stage,Connect.turn_eq,Connect.local_eq,← combine]
    funext j
    rw [atSite,atSite,atSite]
    change front x (28+28*(3*m)) (-42+(-42*↑(3*m)+j)) = _
    rw [show 28+28*(3*m)=84*m+28 by omega]
    congr 1;omega
  have convert (u : Row) (n : Nat) (k j : Int) :
      run (atSite (front u n) k) 3 j = run u (n+3) (k+j+n) := by
    rw [show j=(j-3)+↑(3:Nat) by omega]
    change front (atSite (front u n) k) 3 (j-3) = _
    rw [Connect.local_eq,← combine,atSite,front]
    congr 1;omega
  rw [eq,convert] at a
  rw [eq,Connect.local_eq,← combine] at p
  rw [eq,Connect.turn_eq,Connect.local_eq,← combine] at z
  simp only [atSite,front] at p z
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (congrArg (run x (84*m+31)) (by omega)).trans a
  · exact (congrArg (run x (84*m+33)) (by omega)).trans p.1
  · exact (congrArg (run x (84*m+33)) (by omega)).trans p.2.2.2.2.1
  · exact (congrArg (run x (84*m+56)) (by change _= _+(-(42:Int)+_)+↑(84*m+28+28:Nat);omega)).trans z.1
  · exact (congrArg (run x (84*m+56)) (by change _= _+(-(42:Int)+_)+↑(84*m+28+28:Nat);omega)).trans z.2

end Rule30.PhaseReader.Memory.Route.Switch
