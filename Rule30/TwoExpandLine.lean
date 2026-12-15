import Rule30.TwoExpandEcho

/-!
A reference nearest-neighbor automaton for the expanding clock.
The only moving objects are one pulse and one mirror. The only
stationary object is a controller. This is a separate finite
alphabet. It does not presume a translation to binary Rule 30.
-/
namespace Rule30.Two.Expand.Echo.Line
variable {Q : Type} {a : Q → Order Q} {s : State Q} {q : Q} {n t u : Nat}

inductive Dir where
  | west | stay | east
  deriving DecidableEq

def Dir.dx : Dir → Int
  | .west => -1
  | .stay => 0
  | .east => 1

abbrev Track (α : Type) := Int → Option α
abbrev Move (α : Type) := Dir × α

variable {α β : Type}

def point (i : Int) (x : α) : Track α := fun j => if j=i then some x else none

def fromSide (d : Dir) (x : Option (Move α)) : Option α :=
  x.bind (fun v => if v.1=d then some v.2 else none)

def gather (l c r : Option (Move α)) :=
  fromSide .east l <|> fromSide .stay c <|> fromSide .west r

def collect (f : Int → Option (Move α)) : Track α :=
  fun i => gather (f (i-1)) (f i) (f (i+1))

theorem collect_one {i : Int} {f : Int → Option (Move α)} {d : Dir} {x : α}
    (atSite : f i=some (d,x)) (away : ∀ j, j≠i → f j=none) :
    collect f=point (i+d.dx) x := by
  have h : f=point i (d,x) := by
    funext j
    by_cases g : j=i
    · subst j;simp [point,atSite]
    simp [point,g,away j g]
  rw [h]
  funext j
  cases d <;> simp only [collect,gather,point,Dir.dx] <;>
    split <;> split <;> split <;> split <;> first | omega | rfl

def phase (t : Nat) : Fin 24 := ⟨t%24,by omega⟩
def spin (t : Nat) : Fin 5 := ⟨t%5,by omega⟩
def beat (t : Nat) : Fin 15 := ⟨t%15,by omega⟩

inductive Pulse where
  | start
  | out (v : Speed)
  | back (v : Speed) (i : Fin 15)
  deriving DecidableEq, Repr

abbrev Control (Q : Type) := Q × Fin 24

structure Cell (Q : Type) where
  control : Option (Control Q)
  mirror : Option (Fin 5)
  pulse : Option Pulse

structure World (Q : Type) where
  control : Track (Control Q)
  mirror : Track (Fin 5)
  pulse : Track Pulse

def World.read (w : World Q) (j : Int) : Cell Q :=
  ⟨w.control j,w.mirror j,w.pulse j⟩

def controller (a : Q → Order Q) (c : Cell Q) : Option (Move (Control Q)) :=
  c.control.map fun (q,i) =>
    let q' := if c.pulse.isSome then next (a q) q i.val else q
    (.stay,q',phase (i.val+1))

def reflect (c : Cell Q) : Option (Move (Fin 5)) :=
  c.mirror.map fun i => (if i.val=0 then .east else .stay,spin (i.val+1))

def returning (v : Speed) (i : Fin 15) : Move Pulse :=
  (if distance v i.val<distance v (i.val+1) then .west else .stay,
    .back v (beat (i.val+1)))

def send (a : Q → Order Q) (c : Cell Q) : Option (Move Pulse) := do
  let z ← c.pulse
  if let some (q,i) := c.control then
    match a q with
    | .halt => none
    | op => some (.east,.out (speed op i.val))
  else
    match z with
    | .start => some (.east,.start)
    | .out v => if c.mirror.isSome then some (returning v 0) else some (.east,.out v)
    | .back v i => some (returning v i)

def update (a : Q → Order Q) (w : World Q) : World Q :=
  ⟨collect (fun i => controller a (w.read i)),collect (fun i => reflect (w.read i)),
    collect (fun i => send a (w.read i))⟩

theorem localStep {i : Int} {w z : World Q} (a : Q → Order Q)
    (l : w.read (i-1)=z.read (i-1)) (c : w.read i=z.read i)
    (r : w.read (i+1)=z.read (i+1)) :
    (update a w).read i=(update a z).read i := by
  simp only [update,World.read,collect] at *
  rw [l,c,r]

def alarm (a : Q → Order Q) (w : World Q) :=
  ∃ q i, w.control 0=some (q,i) ∧ a q=.halt ∧ (w.pulse 0).isSome=true

end Rule30.Two.Expand.Echo.Line
