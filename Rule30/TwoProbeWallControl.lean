import Rule30.TwoProbeWall

/-!
Each table lookup uses one sensor. There is no access to either coordinate,
the elapsed time, the speed of the marker, or the separation between arms.
-/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

inductive Mode (Q : Type) where
  | down (q : Q) (d : Rate)
  | up (q : Q) (r : Fin 6)
  deriving DecidableEq, Repr

variable {Q : Type}

def residue (n : Nat) : Fin 6 := ⟨n%6, Nat.mod_lt n (by decide)⟩

def branch (i : Instr Q) (r : Fin 6) : Option (Q × Rate) :=
  match i with
  | .halt => none
  | .incX q => some (q,.raiseX)
  | .incY q => some (q,.raiseY)
  | .decX n z => if r.val%2=0 then some (n,.lowerX) else some (z,.keep)
  | .decY n z => if r.val%3=0 then some (n,.lowerY) else some (z,.keep)

def launch (w : Q × Rate) : Mode Q × Motion := (.down w.1 w.2,.send w.2)

/-- This is the whole adaptive part of the observer. -/
def table (p : Q → Instr Q) (m : Mode Q) (b : Bool) : Option (Mode Q × Motion) :=
  match m with
  | .down q d => if b then some (.up q (residue 1),.receive) else some (launch (q,d))
  | .up q r => if b then (branch (p q) r).map launch
    else some (.up q (residue (r.val+1)),.receive)

structure State (Q : Type) where
  mode : Mode Q
  point : Cursor

def sample (n : Nat) (s : State Q) : Bool :=
  let t := s.point.tick
  let r := match s.mode with
    | .down _ _ => s.point.r
    | .up _ _ => s.point.f
  field n t (site t r)

def walk (p : Q → Instr Q) (n : Nat) (s : State Q) : Option (State Q) :=
  (table p s.mode (sample n s)).map fun z => ⟨z.1,s.point.add z.2.shift⟩

def origin (q : Q) : State Q := ⟨.down q .boot,⟨0,0,0⟩⟩

/-- Signed distances from the marker in the proof only. -/
structure View (Q : Type) where
  mode : Mode Q
  x : Int
  y : Int

def view (n : Nat) (s : State Q) : View Q :=
  ⟨s.mode,gap n s.point.k s.point.r,gap n s.point.k s.point.f⟩

def test (v : View Q) : Bool :=
  match v.mode with
  | .down _ _ => decide (v.x=0)
  | .up _ _ => decide (v.y=0)

def move (v : View Q) (w : Mode Q × Motion) : View Q :=
  match w.2 with
  | .send d => ⟨w.1,v.x-d.take,v.y+d.give⟩
  | .receive => ⟨w.1,v.x+2,v.y-1⟩

def next (p : Q → Instr Q) (v : View Q) : Option (View Q) :=
  (table p v.mode (test v)).map (move v)

theorem readout (n : Nat) (s : State Q) : sample n s=test (view n s) := by
  rcases s with ⟨m,y⟩
  cases m <;> exact observed n y.k _

theorem moved (n : Nat) (s : State Q) (w : Mode Q × Motion) :
    view n ⟨w.1,s.point.add w.2.shift⟩ = move (view n s) w := by
  obtain ⟨q,m⟩ := w
  have a := advance n s.point m
  cases m <;> simp only [view,move] <;> rw [a.1,a.2]

theorem projection (p : Q → Instr Q) (n : Nat) (s : State Q) :
    (walk p n s).map (view n)=next p (view n s) := by
  unfold walk next
  rw [readout]
  change ((table p s.mode _).map _).map _ = (table p s.mode _).map _
  cases table p s.mode (test (view n s)) <;> simp only [Option.map,moved]

theorem onLine {p : Q → Instr Q} {n : Nat} {s u : State Q}
    (h : Aligned s.point) (e : walk p n s=some u) :
    Aligned u.point ∧ ∃ d, Allowed d ∧ u.point = s.point.add d := by
  unfold walk at e
  cases b : table p s.mode (sample n s) with
  | none => simp [b] at e
  | some w =>
    simp only [b,Option.map,Option.some.injEq] at e
    subst u
    exact ⟨aligned h w.2,w.2.shift,allowed w.2,rfl⟩

end Rule30.Two.ProbeWall
