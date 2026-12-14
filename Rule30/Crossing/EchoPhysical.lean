import Rule30.Crossing.EchoLoop

/-!
Physical sites for the current gate, its sender, the next preload,
both writes at the next gate and the ordinary signal path.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Switch (Pair)

/-- All coordinates in this definition are stationary lattice sites.
The two reads at the destination have the same two moving rays. -/
def Samples (x : Row) (k : Nat) (s t : Pair) :=
  let a := 75*k
  let j := -(45:Int)*k
  run x a j = !s.1 ∧ run x a (j+4) = s.1 ∧
  run x (a+5) (j+5) = value s ∧ run x (a+5) (j+9) = s.2 ∧
  run x (a+17) (j-5) = value s ∧
  run x (a+62) (j-58) = true ∧ run x (a+62) (j-54) = true ∧
  run x (a+75) (j-45) = !t.1 ∧ run x (a+75) (j-41) = t.1 ∧
  run x (a+80) (j-40) = value t ∧ run x (a+80) (j-36) = t.2

def Near (x : Row) (s t : Pair) :=
  Switch.bank x (!s.1) s.1 ∧ pair (second x) (value s) s.2 ∧
  front x 17 (-22) = value s ∧
  Switch.bank (atSite (front x 62) (-120)) true true ∧
  Switch.bank (advance x) (!t.1) t.1 ∧ pair (second (advance x)) (value t) t.2

variable {x y : Row} {s t : Pair} {p : Table} {ps : List Table} {k : Nat}

theorem Acting.near (h : Acting x s (p::ps) y) : Near x s (Path.step s p) := by
  have q := moves (p:=p) (y:=program ps y) h.1 h.2
  have z := (branch (p:=p) (y:=program ps y) h.1 h.2 false false).2.1.cells.2.2.2.2.1
  rw [clean_send,Connect.turn_eq,atSite,Bool.xor_false] at z
  exact ⟨h.2.bank,h.2.late,z,q.1,q.2.1.bank,q.2.1.late⟩

theorem Near.physical (h : Near (stage x k) s t) : Samples x k s t := by
  obtain ⟨b,d,f,g,a,e⟩ := h
  have b0 := b.cells.1
  have b4 := b.cells.2.2.2.2.1
  have g0 := g.cells.1
  have g4 := g.cells.2.2.2.2.1
  have a0 := a.cells.1
  have a4 := a.cells.2.2.2.2.1
  rw [pair,second,advance,Connect.local_eq,←combine,stage,Connect.local_eq,←combine] at e
  rw [advance,stage,Connect.local_eq,←combine] at a0 a4
  rw [stage,Connect.local_eq,←combine] at g0 g4 f
  rw [pair,second,stage,Connect.local_eq,←combine] at d
  rw [stage] at b0 b4
  unfold atSite front at b0 b4 g0 g4 f a0 a4 e d
  have move {t : Nat} {i j : Int} {b : Bool} (h : run x t i=b)
      (e : j=i) : run x t j=b := by rw [e];exact h
  dsimp only [Samples]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact move b0 (by omega)
  · exact move b4 (by omega)
  · exact move d.1 (by omega)
  · exact move d.2 (by omega)
  · exact move f (by omega)
  · exact move g0 (by omega)
  · exact move g4 (by omega)
  · exact move a0 (by omega)
  · exact move a4 (by omega)
  · exact move e.1 (by omega)
  · exact move e.2 (by omega)

theorem to_program (ps : List Table) : tape ps = program ps ground := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [tape,program,ih]

theorem measured (s : Pair) (as : List Table) (p : Table) (ps : List Table) :
    Samples (seed s (as++p::ps)) as.length (execute s as) (step (execute s as) p) := by
  have q := reached s as (p::ps)
  rw [Ready,to_program] at q
  exact (Acting.near (show Acting _ _ (p::ps) ground from q)).physical

theorem measured_forever (s : Pair) (pos : 0 < ps.length) (n : Nat)
    (as bs : List Table) (p : Table) (eq : ps = as ++ p::bs) :
    let u := execute (execute s (copies ps n)) as
    Samples (start s ps) (ps.length*n+as.length) u (step u p) := by
  have h := each s ps pos n
  have q : Acting (stage (start s ps) (ps.length*n)) (execute s (copies ps n))
      (as++p::bs) (field ps) := by rw [←eq];exact h
  have w := (Acting.reach as q).near
  rw [←stage_add] at w
  exact w.physical

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
