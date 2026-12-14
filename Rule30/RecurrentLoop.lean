import Rule30.RecurrentCapture

/-!
The same orbit presents two control sites and a stored bit. In this
description the actual Rule 30 gate is a multiplexer. Its output
returns three visits later as the left argument of the same gate.
The proof includes a diagnostic in which the stored bit changes while
both control sites continue on their ordinary trajectories.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

/-- Controls at sites 61 and 67 determine which of the two outer
sites presents the stored bit, possibly complemented. -/
def register (x : Row) (k : Nat) : Triple :=
  let r := run x (time k)
  let a := r (site k-10)
  let b := r (site k-4)
  (a,b,if b then !(inputs x k).1 else (inputs x k).2.2)

def state (s : Phase) : Triple :=
  [(false,true,false),(true,true,false),(false,false,true),(true,false,true),
   (false,true,true),(true,true,true),(false,false,false),(true,false,false)][s.val]!

def clock (q : Triple) : Triple :=
  let (a,b,d) := q
  (!a,b ^^ a,d ^^ (a && b))

def mux (q : Triple) : Bool :=
  let (a,b,d) := q
  if d then a else !b

def flipData (q : Triple) : Triple := (q.1,q.2.1,!q.2.2)

private theorem check (s : Phase) :
    let r := evolve (word s) 3
    let a := r.testBit 58
    let b := r.testBit 64
    let q := values s
    (a,b,if b then !q.1 else q.2.2) = state s ∧
    localRule q.1 q.2.1 q.2.2 = mux (state s) ∧
    (evolve (word s) 6).testBit 67 = (state s).2.2 ∧
    state (s+1) = clock (state s) := by decide +revert +kernel

variable {x : Row} {s : Phase}

theorem register_prefix (h : Has x 0 77 (word s)) : register x 0 = state s := by
  have a := h.after (m:=71) 3 (by decide)
  have e := (check s).1
  rw [a 58 (by decide),a 64 (by decide),← tap h] at e
  exact e

theorem register_frame (x : Row) (k : Nat) :
    register x k = register (frame x k) 0 := by
  have u : inputs (frame x k) 0 = inputs x k := by
    rw [← read_later,Nat.add_zero]
  have field (j : Int) : run (frame x k) (time 0) (site 0-j) = run x (time k) (site k-j) := by
    unfold frame time site
    rw [translate,← run_add]
    congr 1
    omega
  simp only [register,u,field]

theorem Ready.register (h : Ready x s) (k : Nat) :
    Recurrent.register x k = state (advance s k) := by
  rw [register_frame]
  exact register_prefix (fun i hi => (h.after k).data i (by omega))

/-- A fixed single physical site also presents the stored bit three
ticks later, on the ordinary orbit. -/
theorem Ready.stored (h : Ready x s) (k : Nat) :
    run x (13*k+6) (73-6*(k:Int)) = (Recurrent.register x k).2.2 := by
  rw [h.register]
  have a := (h.after k).data.after (m:=90) 6 (by decide)
  have e := (check (advance s k)).2.2.1
  rw [a 67 (by decide)] at e
  unfold frame at e
  rw [translate,← run_add] at e
  exact e

theorem Ready.clock (h : Ready x s) (k : Nat) :
    Recurrent.register x (k+1) = Recurrent.clock (Recurrent.register x k) := by
  rw [h.register,h.register,advance_succ]
  exact (check _).2.2.2

theorem Ready.mux (h : Ready x s) (k : Nat) :
    gate x k = Recurrent.mux (Recurrent.register x k) := by
  rw [local_gate,h.visible,h.register]
  exact (check _).2.1

/-- The same one-tick gate receives a previous output as its left
argument, after two other visits. -/
theorem Ready.route (h : Ready x s) (k : Nat) :
    (inputs x (k+1)).2.2 = !(gate x k) ∧
    (inputs x (k+2)).2.1 = gate x k ∧
    (inputs x (k+3)).1 = gate x k ∧
    gate x (k+3) = localRule (gate x k) (inputs x (k+3)).2.1 (inputs x (k+3)).2.2 := by
  have a := h.next k
  have b := h.next (k+1)
  have c := h.next (k+2)
  rw [local_gate x (k+3)]
  simp [c,b,a]

theorem register_loaded (a b c : Bool) (k : Nat) :
    register (start a b c) (40+8*k) = (a,b,!c) := by
  rw [register_frame,frame_add,← register_frame,(enter a b c).register]
  have e : advance (phase a b c) (8*k) = phase a b c := by
    apply Fin.ext
    unfold advance
    simp only
    omega
  rw [e]
  clear e k
  decide +revert +kernel

theorem mux_loaded (a b c : Bool) (k : Nat) :
    gate (start a b c) (40+8*k) = (if c then !b else a) := by
  have go : gate (start a b c) (40+8*k) = mux (register (start a b c) (40+8*k)) := by
    rw [local_gate,read_later,← local_gate,register_frame,frame_add,← register_frame]
    exact (enter a b c).mux _
  rw [go,register_loaded]
  cases c <;> rfl

/-- Every input reaches either desired write phase in fewer than
eight more visits. That phase then occurs every eight visits. -/
theorem visits (a b c d : Bool) :
    ∃ j : Nat, j < 8 ∧ ∀ r : Nat,
      Ready (frame (start a b c) (40+(j+8*r))) (phaseBit d) := by
  let s := phase a b c
  let j := ((phaseBit d).val+8-s.val)%8
  refine ⟨j,by unfold j; omega,?_⟩
  intro r
  rw [frame_add]
  have eq : advance s (j+8*r) = phaseBit d := by
    apply Fin.ext
    unfold advance j
    simp only
    omega
  rw [← eq]
  exact (enter a b c).after _

/-- A gate write changes only the stored bit of the register view
starting on the next visit. The comparison is universal in the
number of subsequent visits. -/
theorem selected {d : Bool} (h : Ready x (phaseBit d)) (op : Bool) (k : Nat) :
    register (first (probe op x)) k = flipData (register x (k+1)) := by
  rw [register_frame,register_prefix (written_prefix h op k),h.register]
  have flip (d : Bool) (i : Fin 8) :
      state (advance (phaseBit (!d)) i.val) =
        flipData (state (advance (phaseBit d) i.val)) := by decide +revert +kernel
  have eq (s : Phase) : advance s (k+1) = advance s ((k+1)%8) := by
    apply Fin.ext
    unfold advance
    simp only
    omega
  rw [eq,eq (phaseBit d)]
  exact flip d ⟨_,by omega⟩

/-- On the third visit after the gate write just its left argument
changes. The other two inputs of that physical gate are preserved. -/
theorem isolated {d : Bool} (h : Ready x (phaseBit d)) (op : Bool) :
    inputs x 3 = (gate x 0,true,true) ∧
    read (run (probe op x) 38) 53 = (!(gate x 0),true,true) ∧
    run (probe op x) 39 54 ≠ gate x 3 := by
  have e : gate x 0 = !d := by
    rw [local_gate,h.visible,advance_zero,phaseBit_values]
    cases d <;> rfl
  refine ⟨?_,?_,(causal h op).2.2.2⟩
  · rw [h.visible,e]
    cases d <;> rfl
  · have q := written h op 2
    rw [e]
    cases d <;> exact q

end Rule30.Recurrent
