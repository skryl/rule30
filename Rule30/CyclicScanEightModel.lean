import Rule30.DoubleRelayBobbinEight

/-! A four-letter table emits any word at each symbol. A prefix-dependent bit complements the first coordinate of each new letter. The outgoing bit becomes the input to the next entire pass. Two independent tables may alternate indefinitely. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

abbrev Cell := Bool × Bool
abbrev Tape := List Cell
abbrev State := Bool × Tape

structure Table where
  output : Cell → Tape
  toggle : Cell → Bool

/-- Two arbitrary tables alternate on the same queue. They may coincide. -/
abbrev Machine := Bool → Table

def mask (q : Bool) (z : Cell) : Cell := (q ^^ z.1,z.2)

def walk (m : Table) (q : Bool) : Tape → State
  | [] => (q,[])
  | z::w =>
    let next := walk m (q ^^ m.toggle z) w
    (next.1,(m.output z).map (mask q) ++ next.2)

def step (m : Table) (s : State) := walk m s.1 s.2

def evolve (m : Machine) (b : Bool) (s : State) : Nat → State
  | 0 => s
  | n+1 => evolve m (!b) (step (m b) s) n

theorem walk.append (m : Table) (q : Bool) (u v : Tape) :
    walk m q (u++v)=
      let x := walk m q u
      let y := walk m x.1 v
      (y.1,x.2++y.2) := by
  induction u generalizing q with
  | nil => simp [walk]
  | cons z u ih => simp only [List.cons_append,walk,ih,List.append_assoc]

theorem two (m : Machine) (s : State) (n : Nat) :
    evolve m false s (n+2)=evolve m false (step (m true) (step (m false) s)) n := rfl

/-- An actual four-zero gap is the only control token. -/
abbrev Script := List (Option Cell)

def gap (p : Bool) : Script := if p then [none] else []
def pack (s : State) : Script := s.2.map some ++ gap s.1

def scan (p : Bool) : Script → State
  | [] => (p,[])
  | none::w => scan (!p) w
  | some z::w =>
    let t := scan p w
    (t.1,mask p z::t.2)

theorem scan.append (q : Bool) (u v : Script) :
    scan q (u++v)=
      let x := scan q u
      let y := scan x.1 v
      (y.1,x.2++y.2) := by
  induction u generalizing q with
  | nil => simp [scan]
  | cons z u ih => cases z <;> simp only [List.cons_append,scan,ih]

theorem scanned (p : Bool) (s : State) :
    scan p (pack s)=(p ^^ s.1,s.2.map (mask p)) := by
  rcases s with ⟨q,w⟩
  induction w with
  | nil => cases q <;> cases p <;> rfl
  | cons z w ih =>
    simp only [pack,List.map_cons,List.cons_append,scan] at ih ⊢
    rw [ih]

theorem loaded (s : State) : scan false (pack s)=s := by
  have d : mask false=id := by
    funext z
    rcases z with ⟨a,b⟩
    cases a <;> rfl
  rw [scanned,d,List.map_id]
  cases s with
  | mk q w => cases q <;> rfl

def issue (m : Table) (z : Cell) := pack (m.toggle z,m.output z)
def relay (m : Table) (w : Tape) := w.flatMap (issue m)

theorem issued (m : Table) (q : Bool) (w : Tape) : scan q (relay m w)=walk m q w := by
  induction w generalizing q with
  | nil => rfl
  | cons z w ih =>
    rw [relay,List.flatMap_cons,←relay,scan.append,issue,scanned]
    dsimp only
    rw [ih]
    rfl

end Rule30.CyclicScan.Coupled
