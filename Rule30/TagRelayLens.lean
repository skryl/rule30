import Rule30.TagRelayLensRoute

/-! Put any Boolean function of the live register at the ordinary
pin, without overwriting any bit. Every turn retains all eight labels.
The western program may use a different test at every turn. -/
namespace Rule30.TagRelay.Lens
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix (Control)
open HiddenTile.Holly.Home.Radix.Station (Program Round Ready maps)
open Toggle (Op)

def path (o : Op) : Head.Path where
  lead := lead (mask o)
  gate := stage (rank (mask o))
  back := back (mask o)
  src i := src (rank (mask o)) (slot (mask o) i)
  dst i := dst (rank (mask o)) (slot (mask o) i)
  bit := o
  next := id
  leadCost := leadCost _
  backCost := backCost _
  route := route _
  showBit := fun {_ _ i} h => (pin h).trans ((reading _ i).trans (test o i))
  cross := fun h => cross h
  leave := leave _

def control (o : Op) : Control where
  stage := (path o).stage
  next := id
  checked := by
    apply Head.Stream.path (path o)
    constructor
    · intro x y j l h
      change stage (rank (mask o)) x j=stage (rank (mask o)) y j
      apply batchSame _ Toggle.guards.1 l
      intro z u v
      change j+19*↑(10:Nat)≤z at u
      apply batchSame _ (safe _) v
      intro r a b
      change z+19*↑(8:Nat)≤r at a
      exact h r (by omega) b
    · exact fun h => cross h
    intro x y z i r j t u v l e
    exact sameWest u.base v.base (by omega)

def gate (o : Op) : Veto.Gate :=
  ⟨control o,o,fun {_ y i} h => Head.Round.observed (p:=path o) (i:=i) (y:=y) h⟩

variable {x y z w : Row} {i j : Value} {o d : Op} {n : Nat}

theorem display (h : Round x i (control o) y) : run x 66987 1184=o i := (gate o).pin h

theorem return_all (h : Round x i (control o) y) : Packet (run x period) y i := h.returns

/-- The pin values on eight possible initial states identify the command
even though all eight final packets are identical to their initial values. -/
theorem spatial (g : Round x i (control o) y) (h : Round z j (control d) w)
    (u : Scope.spatial x z) : o=d := by
  funext r
  rw [←display (Scope.tested (control o) y r),←display (Scope.tested (control d) w r)]
  exact u.predict g h r _ _ (by decide) (by decide)

theorem temporal (g : Round x i (control o) y) (h : Round z j (control d) w)
    (u : Scope.temporal x z) : o=d :=
  spatial g h (u.space g h)

def script (f : Nat → Op) : Program := fun k => control (f k)

variable {f : Nat → Op}

theorem kept (f : Nat → Op) (n k : Nat) (i : Value) : state (maps (script f)) n i k=i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,ih];rfl

theorem again (h : Ready x (script f) n i) (k : Nat) :
    Ready (orbit x k) (script f) (n+k) i := by
  have u := h.after k
  rwa [kept] at u

theorem every (h : Ready x (script f) n i) (k : Nat) :
    run x (period*k+66987) 1184=f (n+k) i := by
  rw [run_add]
  exact display (o:=f (n+k)) (again h k).round

theorem circuit (f : Nat → Op) (i : Value) :
    ∃x : Row,∀k,run x (period*k+66987) 1184=f k i := by
  refine ⟨Holly.pack (Radix.Station.deck (script f) 0) i,fun k => ?_⟩
  simpa using every (Radix.Station.initial (script f) i) k

theorem alarm (h : Ready x (script f) n i) (d : Op) (t : Nat) :
    (Scope.alarm (control d)).fires (run x t) ↔
      ∃k,t=anchor k ∧ i=4 ∧ f (n+k)=d := by
  constructor
  · intro u
    obtain ⟨k,rfl,a⟩ := (h.spatial _).mp (Scope.short u)
    rw [kept] at a
    rw [anchor,run_add] at u
    exact ⟨k,rfl,a,spatial (o:=f (n+k)) (again h k).round (Scope.ref (control d))
      (fun _ b c => (Scope.window_iff _ _).mp u _ b (by omega))⟩
  rintro ⟨k,rfl,rfl,b⟩
  rw [anchor,run_add,←b]
  exact Scope.show_window (again h k).round

theorem heard (h : Ready x (script f) n i) (d : Op) (t : Nat) :
    Scope.heard (control d) x t ↔ ∃k,t=anchor k ∧ i=4 ∧ f (n+k)=d := by
  constructor
  · intro u
    obtain ⟨k,rfl,a⟩ := (h.vertical _).mp (Scope.quick u)
    rw [kept] at a
    refine ⟨k,rfl,a,temporal (o:=f (n+k)) (again h k).round (Scope.ref (control d)) ?_⟩
    intro v l e
    rw [Home.orbit,←run_add,←Nat.add_assoc]
    exact u v (by omega)
  rintro ⟨k,rfl,rfl,b⟩ j l
  rw [anchor,Nat.add_assoc,run_add,←b]
  exact Scope.show_temporal (again h k).round j l

end Rule30.TagRelay.Lens
