import Rule30.DoubleRelayBobbinTrackHeddleRead

/-! A single-cell change to the generated register affects one of
the following two gates, whatever its eastern continuation. Nothing
in the western controller needs repairing after an intervention. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle
set_option Elab.async false

def set (x : Row) (b : Bool) : Row := fun i => if i=2 then b else x i

variable {x : Row}

theorem Ready.set (h : Ready x) (b : Bool) : Ready (Heddle.set x b) := by
  apply h.replace
  intro i l
  rw [Heddle.set,if_neg (by omega)]

/-- Two generated NOR outputs. The first gate reads site 3 on
entry. The second consumes both values freshly written on tick 1. -/
theorem Ready.pair (h : Ready x) :
    run x 1 2= !(x 2 || x 3) ∧ run x 1 3=(x 2 ^^ (x 3 || x 4)) ∧
    run x 2 2=(x 2 && (x 3 || x 4)) := by
  have a : run x 1 2= !(x 2 || x 3) := h.tick 0
  have b : run x 1 3=(x 2 ^^ (x 3 || x 4)) := rfl
  have c : run x 2 2= !(run x 1 2 || run x 1 3) := h.tick 1
  refine ⟨a,b,?_⟩
  rw [c,a,b]
  cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl

theorem Ready.causal (h : Ready x) (b : Bool) :
    run (Heddle.set x b) 1 2= !(b || x 3) ∧
    run (Heddle.set x b) 1 3=(b ^^ (x 3 || x 4)) ∧
    run (Heddle.set x b) 2 2=(b && (x 3 || x 4)) :=
  (h.set b).pair

/-- At every visit the current site 3 says which tick is guaranteed
to witness the change at site 2. Both visits continue indefinitely. -/
theorem Ready.effect (h : Ready x) (n : Nat) :
    let y := run x (11*n)
    let z := Heddle.set y (!y 2)
    let d := if y 3 then 2 else 1
    Ready z ∧ run z d 2= !run y d 2 ∧ run z 1 3= !run y 1 3 := by
  let y := run x (11*n)
  have g : Ready y := h.returning n
  have a := g.causal (!y 2)
  change Ready (Heddle.set y (!y 2)) ∧
    run (Heddle.set y (!y 2)) (if y 3 then 2 else 1) 2=
      !run y (if y 3 then 2 else 1) 2 ∧ run (Heddle.set y (!y 2)) 1 3= !run y 1 3
  refine ⟨g.set _,?_,?_⟩
  · cases b : y 3
    · rw [if_neg (by decide),a.1,g.pair.1,b]
      simp
    rw [if_pos rfl,a.2.2,g.pair.2.2,b]
    simp
  rw [a.2.1,g.pair.2.1]
  cases y 2 <;> cases y 3 <;> cases y 4 <;> rfl

/-- The intervention is at the particular result of the previous
round and changes a later NOR, even when all earlier ticks are kept. -/
theorem Ready.feedback (h : Ready x) (n : Nat) :
    let y := run x (11*(n+1))
    let z := Heddle.set y (!update (sample x (11*n)) (fresh x n))
    let d := if y 3 then 2 else 1
    Ready z ∧ run z d 2= !sample x (11*(n+1)+d) ∧
      run z 1 3= !run x (11*(n+1)+1) 3 := by
  dsimp only [sample]
  rw [←h.loop,run_add,run_add]
  exact h.effect (n+1)

end Rule30.DoubleRelay.Bobbin.Track.Heddle
