import Rule30.DrumPitchLogicIntakeTernaryTable
import Rule30.DrumPitchLogicIntakeTripleGates

/-! Every Boolean function of the three independent eastern sites
is computed into the input of an arbitrary continuing register
program. A caller may choose both output bits as a function of the
result. The next program starts with its own slot numbered zero. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Ternary
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

abbrev Gate := Bool → Bool → Bool → Bool

def table (f : Gate) : Table :=
  Triple.Gates.encode (f false false false) (f false false true)
    (f false true false) (f false true true) (f true false false)
    (f true false true) (f true true false) (f true true true)

theorem lookup (f : Gate) (a c d : Bool) :
    applyBit (table f) (output (branch (table f)) a c d)=f a c d := by
  rw [covers]
  change (table f).val.testBit (Triple.Gates.index a c d)=f a c d
  rw [table,Triple.Gates.bits]
  cases a <;> cases c <;> cases d <;> rfl

variable (f : Gate) (emit : Bool → Data) (p : Program) {R : Nat} (h : 2≤R)

def load : Program
  | 0 => fun u => emit (applyBit (table f) u)
  | j+1 => p j

def source : Pair.Source := Pair.Write.source (load f emit p) h
def path := decoder (branch (table f))

variable (a c d : Bool) (tail : Row)

def row := (path f).row (source f emit p h) a c d tail

theorem continuation (j m : Nat) :
    Logic.tape (load f emit p) R (j+1) m=Logic.tape p R j m := by
  unfold Logic.tape
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [Supply.tape,Supply.tape,ih]
    rfl

theorem result (j : Nat) :
    state (load f emit p) ((path f).result a c d) (j+1)=state p (emit (f a c d)) j := by
  induction j with
  | zero =>
    change emit (applyBit (table f) (output (branch (table f)) a c d))=emit (f a c d)
    rw [lookup]
  | succ j ih =>
    rw [state,ih,state,load]

/-- All unread commands are available to the continuing program,
including the entire first slot. -/
theorem stored (j : Nat) :
    Stored p R j (stepBy ((path f).base (source f emit p h) a c d tail) (408+20*R*(j+1)))
      (state p (emit (f a c d)) j) := by
  have z := (path f).stored a c d tail (load f emit p) h (j+1)
  rw [result] at z
  intro m
  have t := z m
  rw [continuation] at t
  exact t

theorem observe (j : Nat) :
    let y := Penta.Tern.frame (run (row f emit p h a c d tail) 17) (408+20*R*(j+1))
    let u := state p (emit (f a c d)) j
    y (-1)=front u ∧ y 2=rear u ∧ y 4=status u ∧ Signals y R u ∧ Fresh p R j y u := by
  have z := (stored f emit p h a c d tail j).enter
  rw [place,←Fold.frameAt] at z
  obtain ⟨v,w⟩ := Door.pins (z.1 0)
  exact ⟨v,w,z.2,(runSlot h (z.1 0)).2,z.1⟩

theorem periodic (start r : Nat) (hr : 0<r) (cycle : ∀j,start≤j → p (j+r)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (row f emit p h a c d tail) := by
  apply (path f).periodic a c d tail (load f emit p) h (start+1) r hr
  intro j hj
  obtain _ | j := j
  · omega
  rw [show j+1+r=j+r+1 by omega,load,load,cycle _ (by omega)]

theorem physical (b : Bool) (h₂ : 2≤(2:Nat)) :
    let x := row f (fun v => mk v b) p h₂ a c d tail
    let u := mk (f a c d) b
    run x 485 (-217)=a ∧ run x 4697 (-2161)=c ∧ run x 4697 (-2158)=a ∧
    run x 17489 (-8065)=f a c d ∧ run x 17489 (-8062)=b ∧
    run x 17489 (-8060)=(!(f a c d && b)) ∧
    run x 19049 (-8785)=front (p 0 u) ∧ run x 19049 (-8782)=rear (p 0 u) ∧
    run x 19049 (-8780)=status (p 0 u) := by
  let s := source f (fun v => mk v b) p h₂
  have u := ((path f).firstCard s a c d tail).2.2.1
  have v := ((path f).secondCard s a c d tail).2
  have r := observe f (fun v => mk v b) p h₂ a c d tail 0
  have t := observe f (fun v => mk v b) p h₂ a c d tail 1
  have l : ∀i j,front (mk i j)=i := by decide
  have e : ∀i j,rear (mk i j)=j := by decide
  rw [Fold.location] at u
  rw [Triple.Displays,Fold.location,Fold.location] at v
  simp only [state,status,l,e,Penta.Tern.frame,←run_add] at r
  simp only [state,Penta.Tern.frame,←run_add] at t
  exact ⟨u,v.1,v.2.1,r.1,r.2.1,r.2.2.1,t.1,t.2.1,t.2.2.1⟩

/-- One initial background per function and continuing program.
Only the three indicated cells are set. Every value is read from
that same unmodified orbit, including the first subsequent write. -/
theorem literal (b : Bool) (start r : Nat) (hr : 0<r) (cycle : ∀j,start≤j → p (j+r)=p j) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,8581≤i → x i=tail i) ∧
      ∀a c d,
        let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        let u := mk (f a c d) b
        run y 485 (-217)=a ∧ run y 4697 (-2161)=c ∧ run y 4697 (-2158)=a ∧
        run y 17489 (-8065)=f a c d ∧ run y 17489 (-8062)=b ∧
        run y 17489 (-8060)=(!(f a c d && b)) ∧
        run y 19049 (-8785)=front (p 0 u) ∧ run y 19049 (-8782)=rear (p 0 u) ∧
        run y 19049 (-8780)=status (p 0 u) := by
  have h₂ : 2≤(2:Nat) := by decide
  let s := source f (fun v => mk v b) p h₂
  refine ⟨(path f).row s false false false tail,
    periodic f (fun v => mk v b) p h₂ false false false tail start r hr cycle,
    (path f).exterior s false false false tail,?_⟩
  intro a c d
  dsimp only
  rw [Fold.put]
  exact physical f p a c d tail b h₂

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Ternary
