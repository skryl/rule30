import Rule30.CouplerCellHalf

/-! A graph describing an arbitrary western process, with edges
labelled by the first bit of the unknown eastern half-line. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

structure Net where
  Vertex : Type
  last : Vertex → Bool
  edge : Vertex → Bool → Vertex → Prop

def widen (g : Net) : Net where
  Vertex := g.Vertex × Bool
  last := Prod.snd
  edge p b q := g.edge p.1 p.2 q.1 ∧ q.2=localRule (g.last p.1) p.2 b

def layer (g : Net) : Nat → Net
  | 0 => g
  | n+1 => layer (widen g) n

def stepAt (b : Bool) (y : Half) : Half
  | 0 => localRule b (y 0) (y 1)
  | i+1 => localRule (y i) (y (i+1)) (y (i+2))

def Fits (g : Net) (n : Nat) (s : Nat → g.Vertex) (y : Nat → Half) :=
  ∀t,g.edge (s t) (y t 0) (s (t+1)) ∧
    ∀i<n,y (t+1) i=stepAt (g.last (s t)) (y t) i

def Open (g : Net) (n : Nat) := ∃s y,Fits g n s y
def Walk (g : Net) := ∃s : Nat → g.Vertex,∃b : Nat → Bool,∀t,
    g.edge (s t) (b t) (s (t+1))

variable {g h : Net} {n : Nat}

theorem empty : Open g 0 ↔ Walk g := by
  constructor
  · rintro ⟨s,y,w⟩
    exact ⟨s,fun t => y t 0,fun t => (w t).1⟩
  rintro ⟨s,b,e⟩
  exact ⟨s,fun t _ => b t,fun t => ⟨e t,fun i l => False.elim (by omega)⟩⟩

theorem lift : Open g (n+1) ↔ Open (widen g) n := by
  constructor
  · rintro ⟨s,y,w⟩
    refine ⟨fun t => (s t,y t 0),fun t i => y t (i+1),fun t =>
      ⟨⟨(w t).1,(w t).2 0 (by omega)⟩,?_⟩⟩
    intro i l
    cases i with
    | zero => exact (w t).2 1 (by omega)
    | succ i => exact (w t).2 (i+2) (by omega)
  rintro ⟨s,y,w⟩
  let z (t : Nat) : Half := fun
    | 0 => (s t).2
    | i+1 => y t i
  refine ⟨fun t => (s t).1,z,fun t => ⟨(w t).1.1,?_⟩⟩
  intro i l
  cases i with
  | zero => exact (w t).1.2
  | succ i =>
    cases i with
    | zero => exact (w t).2 0 (by omega)
    | succ i => exact (w t).2 (i+1) (by omega)

theorem projection (g : Net) (n : Nat) : Open g n ↔ Walk (layer g n) := by
  induction n generalizing g with
  | zero => exact empty
  | succ n ih => exact lift.trans (ih _)

theorem narrow (l : Open g n) {m : Nat} (e : m≤n) : Open g m := by
  obtain ⟨s,y,f⟩ := l
  exact ⟨s,y,fun t => ⟨(f t).1,fun i u => (f t).2 i (by omega)⟩⟩

def Infinite (g : Net) := ∀n,Open g n

theorem next : Infinite g ↔ Infinite (widen g) := by
  constructor
  · exact fun h n => lift.mp (h _)
  exact fun h n => narrow (lift.mpr (h n)) (by omega)

end Rule30.Coupler.Wicket.Cell.Drive.Graph
