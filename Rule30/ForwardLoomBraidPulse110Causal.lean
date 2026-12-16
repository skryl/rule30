import Rule30.ForwardLoomBraidPulse110Alarm

/-! Each output depends on each incoming cell. At every ordinary
111 occurrence, a single change on any one wire permanently changes
the subsequent sequence of observed triples. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Scan (rule110)

inductive Wire | a | b | c

def Wire.read (i : Wire) (s : Data) : Bool :=
  match i with | .a => s.a | .b => s.b | .c => s.c

def Wire.flip (i : Wire) (s : Data) : Data :=
  match i with
  | .a => {s with a:= !s.a}
  | .b => {s with b:= !s.b}
  | .c => {s with c:= !s.c}

theorem active (u : Bool) (i j : Wire) :
    ∃s : Data,j.read (step u s)≠j.read (step u (i.flip s)) := by
  cases u <;> cases i <;> cases j <;> first
    | exact ⟨⟨true,true,true⟩,by decide⟩
    | exact ⟨⟨false,true,false⟩,by decide⟩

theorem liveRule (p : Plan) (a : Data) (e : Row) (k : Nat) (h : p.arm k=false) :
    let x := atTurn (p.seed a e) k
    let y := atTurn (p.seed a e) (k+1)
    y 4=rule110 (x 7) (x 5) (x 4) := by
  have r := (p.runAll a e k).2.readout
  have t := (p.runAll a e (k+1)).2.readout
  rw [Plan.value,Nat.zero_add,h,←r] at t
  exact congrArg Data.c t

theorem direct (p : Plan) (a : Data) (e : Row) (k : Nat) (s : Data) :
    let x := atTurn (p.seed a e) k
    read (next (pins x s))=step (p.arm k) s := by
  obtain ⟨l,h⟩ := p.runAll a e k
  exact (substitute (u:=p.arm k) (l.trans (installed p k)) h s).2.readout

def Phase.iterate (s : Phase) : Nat → Phase
  | 0 => s
  | k+1 => Phase.advance false (s.iterate k)

theorem valuePhase (s : Phase) (n r : Nat) :
    normal.value s.data n r=(s.iterate r).data := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Plan.value,ih,Phase.iterate]
    exact Phase.correct _ _

theorem phasesDiffer {s t : Phase} (h : s≠t) (r : Nat) :
    (s.iterate r).data≠(t.iterate r).data := by
  have inject (a b : Phase) : a≠b → Phase.advance false a≠Phase.advance false b := by
    cases a <;> cases b <;> decide
  have distinct (a b : Phase) : a≠b → a.data≠b.data := by
    cases a <;> cases b <;> decide
  apply distinct
  induction r with
  | zero => exact h
  | succ r ih => exact inject _ _ ih

def Wire.destination (i : Wire) : Phase :=
  match i with | .a | .b => .high | .c => .rise

theorem firstChange (i : Wire) :
    step false (i.flip Phase.high.data)=i.destination.data ∧
    i.destination≠.low ∧ (step false (i.flip Phase.high.data)).c=true ∧
    (step false Phase.high.data).c=false := by
  cases i <;> decide

theorem persistent (e : Row) (k r : Nat) (i : Wire) :
    let x := atTurn (normal.board e) (4*k)
    let y := next (pins x (i.flip Phase.high.data))
    read x=Phase.high.data ∧
    read (atTurn y r)≠read (atTurn (next x) r) := by
  obtain ⟨l,h⟩ := normal.ready e (4*k)
  rw [cycle] at h
  obtain ⟨l0,h0⟩ := regenerate (u:=false) l h
  obtain ⟨l1,h1⟩ := substitute (u:=false) l h (i.flip Phase.high.data)
  rw [(firstChange i).1] at h1
  rw [Phase.correct] at h0
  have a := (normal.follow _ _ r l0 h0).2.readout
  have b := (normal.follow _ _ r l1 h1).2.readout
  rw [valuePhase] at a b
  dsimp only
  rw [a,b,h.readout]
  exact ⟨rfl,phasesDiffer (firstChange i).2.1 r⟩

end Rule30.ForwardLoom.Braid.Pulse110
