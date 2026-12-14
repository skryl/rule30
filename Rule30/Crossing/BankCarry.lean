import Rule30.Crossing.BankHistory

/-!
At a chosen round a computed write determines which of the next two
preloaded sites will be changed. There is also an unbounded family of
tapes on which a change to any one intermediate value affects every
later pair, regardless of the independent data at those destinations.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Packet Plan.Packed Routing Strip
open Switch (Pair stage deliver tap)

variable {x : Row} {s : Pair} {ps : List Pair} {u v a b : Bool}

theorem Ready.toggle (h : Ready x (u,v) ps) (g : Bool) :
    Ready (tap x 0 g) (u ^^ g,v) ps := by
  refine ⟨?_,?_⟩
  · intro i hi
    simp [tap,show i ≠ 0 by omega,h.1 i hi]
  intro i hi
  have change : ∀ r t w : Bool, ∀ j : Fin 6,
      (Switch.packet (r ^^ w) t).testBit j.val =
      ((Switch.packet r t).testBit j.val ^^ (decide (j.val=0) && w)) := by decide +kernel
  rw [tap,change _ _ _ ⟨i,hi⟩,h.2 i hi]
  simp [show ((i:Int)=0) ↔ i=0 by omega]

/-- The first three diagnostics alter the transmitted value. The
fourth changes just the cell written to the first destination at
tick 28. All four influence the next target selection. -/
theorem two_targets (h : Ready x (true,v) ((a,true)::(b,true)::ps)) (d e f g : Bool) :
    let y := tap (deliver x d e f) 0 g
    let r := a ^^ Switch.payload v d e f ^^ g
    Ready y (r,true) ((b,true)::ps) ∧ run y 3 3 = !r ∧
    Switch.bank (atSite (front y 5) (-42)) b true ∧
    Ready (Switch.block.turn y) (b ^^ r,r) ps := by
  have q := (h.diagnostic d e f).2
  rw [show altered (true,v) (a,true) d e f = (a ^^ Switch.payload v d e f,true) by
    simp [altered,update]] at q
  have r := q.toggle g
  refine ⟨r,by simpa using r.read.2.2,r.input,?_⟩
  have eq (z : Bool) : route (z,true) (b,true) = (b ^^ z,z) := by
    cases b <;> cases z <;> decide
  rw [←eq]
  exact r.next

theorem ordinary_targets (h : Ready x (true,v) ((a,true)::(b,true)::ps)) :
    let r := a ^^ v
    run x 5 (-37) = a ∧ run x 28 (-14) = r ∧
    run x 31 (-11) = !r ∧
    run x 33 (-51) = b ∧ run x 33 (-47) = true ∧
    run x 56 (-28) = (b ^^ r) ∧ run x 56 (-24) = r := by
  have q := physical h
  have w := h.next
  rw [show route (true,v) (a,true)=(a ^^ v,true) by cases a <;> cases v <;> decide] at w
  have p := physical w
  have eq (n : Nat) (j : Int) :
      run (Switch.block.turn x) n j = run x (28+n) (j-14) := by
    have r : run (Switch.block.turn x) n j = front (Switch.block.turn x) n (j-n) := by
      rw [front,show j-(n:Int)+n=j by omega]
    rw [r,Connect.turn_eq,Connect.local_eq,←combine,atSite,front]
    change run x (28+n) (-42+(j-n)+↑(28+n)) = _
    congr 1;omega
  simp only [eq] at p
  have z (t : Bool) : route (t,true) (b,true)=(b ^^ t,t) := by
    cases b <;> cases t <;> decide
  rw [z] at p
  exact ⟨q.1,w.cells.1,by simpa [eq] using w.read.2.2,p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩

def phase (s : Pair) : Nat := if s.2 then 1+s.1.toNat else 0
def line (as : List Bool) := as.map (fun z => (z,true))

theorem keeps (s t : Pair) (a : Bool) :
    phase (route s (a,true)) = phase (route t (a,true)) ↔ phase s = phase t := by
  obtain ⟨p,q⟩ := s
  obtain ⟨r,z⟩ := t
  cases p <;> cases q <;> cases r <;> cases z <;> cases a <;> decide

theorem survives (s t : Pair) (as : List Bool) :
    phase (send s (line as)) = phase (send t (line as)) ↔ phase s = phase t := by
  induction as generalizing s t with
  | nil => rfl
  | cons a as ih => exact (ih _ _).trans (keeps s t a)

private theorem different {y : Row} {t : Pair} (p : Ready x s ps)
    (q : Ready y t ps) (ne : phase s ≠ phase t) :
    Same x y 0 ∧ (x 0 ≠ y 0 ∨ x 4 ≠ y 4) ∧
    (run x 1 5 ≠ run y 1 5 ∨ run x 3 3 ≠ run y 3 3) := by
  refine ⟨fun i hi => (p.1 i hi).trans (q.1 i hi).symm,?_⟩
  rw [p.cells.1,p.cells.2,q.cells.1,q.cells.2,p.read.1,q.read.1,p.read.2.2,q.read.2.2]
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> revert ne <;> decide

/-- All suffix programs are identical. Any odd number of the first
three flips changes every subsequent pair and at least one physical
read of that pair. The intermediate low data may be arbitrary. -/
theorem long_link (as : List Bool)
    (h : Ready x s ((a,true)::(line as ++ ps))) (d e f : Bool)
    (odd : (d ^^ e ^^ f) = true) :
    let y := stage (deliver x d e f) as.length
    let z := stage (Switch.block.turn x) as.length
    Same y z 0 ∧ (y 0 ≠ z 0 ∨ y 4 ≠ z 4) ∧
    (run y 1 5 ≠ run z 1 5 ∨ run y 3 3 ≠ run z 3 3) := by
  have p := Ready.pass (line as) (h.diagnostic d e f).2
  have q := Ready.pass (line as) h.next
  have ne : phase (altered s (a,true) d e f) ≠ phase (route s (a,true)) := by
    obtain ⟨u,v⟩ := s
    cases u <;> cases v <;> cases a <;> cases d <;> cases e <;> cases f <;>
      revert odd <;> decide
  have eq := different p q (fun z => ne ((survives _ _ as).mp z))
  simpa [line] using eq

end Rule30.PhaseReader.Memory.Route.Banks
