import Rule30.QuickStopFreeCode

/-! A stationary two-symbol queue on the eleven-tick clock. -/
namespace Rule30.Quick.Stop.Free.Port.Loopback

-- Two appendants, ε and 11. The second rule runs only on odd steps.
def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [] else [true,true]⟩
abbrev Cfg := CTS.Config program
def config (s : Bool) (w : List Bool) : Cfg := ⟨⟨s.toNat,by cases s <;> decide⟩,w⟩

def tape (x : Row) : List Bool :=
  if x 18 then if x 21 then [x 22] else [x 22,!(x 23)] else []

def append (x : Row) := x 21 && x 22 && x 24

-- The western 001 identifies a return even on the first row.
def mark (x : Row) := x (-2)=false ∧ x (-1)=false ∧ x 0=true

def Done (x : Row) := Armed x ∧ x 18=false ∧ First (trial x) 1

def Last (x : Row) (v : Bool) :=
  Primed x ∧ x 21=true ∧ x 22=v ∧ append x=false ∧ delay x=2

def Write (x : Row) := Neutral x ∧ operand x=79

def Both (x : Row) := Neutral x ∧ operand x=42

variable {x : Row} {v : Bool}

theorem present (a : Primed x) : x 18=true := by
  have h := congrArg (fun z : Nat => z.testBit 18) a.2
  dsimp only at h
  rw [←Agree.truncate _ _ 18 (by decide),low_bit _ (by decide)] at h
  exact h

theorem bits (x : Row) :
    x 21=(operand x).testBit 0 ∧ x 22=(operand x).testBit 1 ∧
    x 23=(operand x).testBit 2 ∧ x 24=(operand x).testBit 3 :=
  ⟨(Port.bit x (i:=0) (by decide)).symm,(Port.bit x (i:=1) (by decide)).symm,
    (Port.bit x (i:=2) (by decide)).symm,(Port.bit x (i:=3) (by decide)).symm⟩

theorem Done.read (a : Done x) : tape x=[] := by rw [tape,a.2.1];rfl

theorem Last.read (a : Last x v) : tape x=[v] := by
  rw [tape,present a.1,a.2.1,a.2.2.1]
  rfl

theorem Write.read (a : Write x) : tape x=[true] ∧ append x=true := by
  obtain ⟨u,w,_,s⟩ := bits x
  rw [tape,append,present a.1.primed,u,w,s,a.2]
  constructor <;> rfl

theorem Both.read (a : Both x) : tape x=[true,true] ∧ append x=false := by
  obtain ⟨u,w,z,s⟩ := bits x
  rw [tape,append,present a.1.primed,u,w,z,s,a.2]
  decide

theorem Both.pop (a : Both x) : Write (run x 11) := by
  refine ⟨a.1.returned 1,?_⟩
  rw [a.1.toggle.2,a.2]

theorem Write.fill (a : Write x) : Both (run x 11) := by
  refine ⟨a.1.returned 1,?_⟩
  rw [a.1.toggle.2,a.2]

theorem Last.pop (a : Last x v) : Done (run x 11) := by
  have d := a.2.2.2.2
  refine ⟨a.1.armed.reset a.1.wait,?_,?_,?_⟩
  · have q := a.1.stages (t:=11) (by rw [d];decide)
    rw [d] at q
    obtain ⟨j,h⟩ := q.2
    have b : ∀ i : Fin (stage 2 11).size,((stage 2 11).get i.val).testBit 18=false :=
      by decide +kernel
    have e := b j
    rw [←h,←Agree.truncate _ _ 18 (by decide),low_bit _ (by decide)] at e
    exact e
  · rw [trial,←run_add]
    have q := a.1.flight (by omega) (t:=2) (by omega)
    rw [d] at q
    exact q
  · intro i l
    rw [show i=0 by omega]
    have q := a.1.flight (by omega) (t:=1) (by omega)
    rw [d] at q
    exact q

end Rule30.Quick.Stop.Free.Port.Loopback
