import Rule30.DoubleTapePentRewritePass
import Rule30.TwoFiveGuardedPeriodic

/-!
The same program can repeatedly consume and overwrite distant
pending commands. The payload need only return a nonzero phase to
send true. A fixed program or an ultimately repeating program gives
an ultimately periodic initial tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
open Two.Feedback
open Routing.Op
set_option Elab.async false

def active (s : State) : Bool := decide (s≠0)

theorem signal {x : Row} {s : State} (m : Mode x s) : Signal x (active s) := by
  have c : ∀ z : State, 1<Pent.width z ∧ (raw z).testBit 0=active z ∧
      (raw z).testBit 1=true := by decide +kernel
  have u := (c s).1
  exact ⟨(m.now 0 (by omega)).trans (c s).2.1,(m.now 1 u).trans (c s).2.2⟩

theorem active_phase (b : Bool) : active (phase b)=b := by cases b <;> rfl

def align (x : Row) : Row := fun j => x (j-(-2))

theorem aligned (x : Row) (t : Nat) : run (align x) t=align (run x t) := by
  funext i
  unfold align
  exact Recurrent.translate _ _ _ _

def Pass.tile (p : Pass) : Five.Guarded.Tile where
  ticks := p.period
  cells := p.period
  pos := by unfold period;omega
  act b := active (p.next b)
  make := p.make
  Observed x := ∃ y, p.Trace (run (align x) p.date) y (p.digit ^^ x 0)
  preserve := p.preserve
  send := by
    intro x y l f
    have a : Down (align x) (p.make y) := by
      intro i hi
      rw [shift,align,Int.add_sub_cancel]
      exact l i hi
    have b : Signal (align x) (x 0) := ⟨rfl,f⟩
    have g := Pass.natural (p:=p) a b
    obtain ⟨u,w⟩ := Pass.send (p:=p) a b
    rw [aligned] at u w
    have z := signal w
    change _ ∧ LeftEq (Five.Guarded.after x p.period p.period) y ∧
      Five.Guarded.after x p.period p.period 0=_ ∧ Five.Guarded.after x p.period p.period 1=true
    rw [←Three.Cards.run_after]
    refine ⟨⟨y,g⟩,?_,z.1,z.2⟩
    intro i hi
    have d := u i hi
    rwa [shift,align,Int.add_sub_cancel] at d

abbrev Program := Nat → Pass
def tiles (p : Program) : Five.Guarded.Stream := fun i => (p i).tile
def tape (p : Program) := Five.Guarded.tape (tiles p)
def input (p : Program) (q : Bool) := align (Five.Guarded.seed (tiles p) q)
def clock (p : Program) := Five.Guarded.time (tiles p)
def state (p : Program) := Five.Guarded.value (tiles p)

def Ready (p : Program) (i : Nat) (x : Row) (q : Bool) :=
  Down x (tape p i) ∧ Signal x q

variable {p : Program} {x : Row} {q : Bool} {i : Nat}

theorem single (p : Program) (j : Int) : input p false j≠input p true j ↔ j= -2 := by
  rw [input,input,align,align,Five.Guarded.single];omega

theorem start (p : Program) (q : Bool) : Ready p 0 (input p q) q := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [shift,input,align,Int.add_sub_cancel,Five.Guarded.seed,if_pos hi]
    rfl
  simp [Signal,input,align,Five.Guarded.seed]

theorem Ready.prepared (a : Ready p i x q) : Down x ((p i).make (tape p (i+1))) :=
  LeftEq.trans a.1 (Five.Guarded.supply (tiles p) i)

theorem Ready.trace (a : Ready p i x q) :
    (p i).Trace (run x (p i).date) (tape p (i+1)) ((p i).digit ^^ q) :=
  Pass.natural a.prepared a.2

theorem Ready.step (a : Ready p i x q) :
    Ready p (i+1) (run x (p i).period) (active ((p i).next q)) := by
  have v := Pass.send (p:=p i) a.prepared a.2
  exact ⟨v.1,signal v.2⟩

theorem Ready.switched (a : Ready p i x q) :
    Ready p (i+1) (run ((p i).change x) ((p i).period-(p i).date))
      (active ((p i).output (!((p i).digit ^^ q)))) := by
  have v := Pass.switched (p:=p i) a.prepared a.2
  exact ⟨v.lower,signal v.phase⟩

theorem Ready.path (a : Ready p i x q) {t : Nat} (l : t≤(p i).distance) :
    let k := (p i).distance
    run x t (-4-2*k+t)=(p i).digit ∧ Signal (wait x t) q ∧
      ∀ j : Int, -4-2*k+t<j → j< -2-t → run x t j=false :=
  converge (k:=(p i).distance) (d:=(p i).digit)
    (y:=Control.Dense.load (codes false) ((p i).tail (tape p (i+1)))) a.prepared a.2 l

theorem execute (p : Program) (q : Bool) (i : Nat) :
    Ready p i (run (input p q) (clock p i)) (state p q i) := by
  induction i with
  | zero => exact start p q
  | succ i ih =>
    rw [show clock p (i+1)=clock p i+(p i).period from rfl,run_add]
    exact ih.step

theorem command_bit (p : Program) (q : Bool) (i : Nat) :
    run (input p q) (clock p i+(p i).date) (p i).site=((p i).digit ^^ state p q i) := by
  rw [run_add]
  exact (execute p q i).trace.pin

theorem periodic (p : Program) (q : Bool) (i k : Nat) (pos : 0<k)
    (h : ∀ j, i≤j → p (j+k)=p j) :
    Rule30.Rotor.Front.Pulse.eventuallyRepeats (Five.Guarded.seed (tiles p) q) :=
  Five.Guarded.periodic _ _ i k pos (fun j l => by rw [tiles,tiles,h _ l])

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
