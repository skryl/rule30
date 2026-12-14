import Rule30.ForwardBroadcastClock
import Rule30.ForwardBroadcastEdit

/-!
A selected receiver may instead contain independently chosen data.
Give all three bits at the first load and both targets at their
first use. Reversing the finite prefixes is part of producing the
initial row. The machine itself evolves by the forward rule.
-/
namespace Rule30.ForwardBroadcast
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through)

def initialLow (b : Block) (r : Frame) :=
  passes (b.store (loadAt b) r.tape) (loadAt b)

def targets (b : Block) (r : Frame) : Frame :=
  let w := (b.view (initialLow b r) (beforeAt b)).raw
  ⟨{w with d := r.raw.d},r.e⟩

def rawInput (b : Block) (r : Frame) :=
  passes (b.store (beforeAt b) (targets b r).tape) (beforeAt b)

def compile (v : Frame) (b : Block) (r : Frame) : Tape := fun j =>
  if j≤b.d+5 then passes (rawInput b r) (start v) j else false

def request (b : Block) (first second : Bool) (data : Pair) : Frame :=
  let p := planFor b
  ⟨⟨false, first ^^ second ^^ p.toggle ^^ p.bias, first ^^ p.swap, data.left⟩,data.right⟩

variable {b : Block} {v : Frame} {x : Tape}

theorem install (b : Block) (t : Nat) (r : Frame) :
    let x := passes (b.store t r.tape) t
    Through x b.base b.d ∧ b.view x t=r := by
  dsimp only
  refine ⟨?_,?_⟩
  · apply ForwardReach.backward (t:=t)
    rw [cancel]
    exact b.prefix _ _
  rw [Block.view,cancel]
  exact congrArg (fun w : Tape => Frame.mk ⟨w 0,w 1,w 2,w 3⟩ (w 4)) (b.unpack t r.tape)

theorem raw_correct (b : Block) (r : Frame) :
    Through (rawInput b r) b.base b.d ∧ load b (rawInput b r)=r.low ∧
    (b.view (rawInput b r) (beforeAt b)).targets=r.targets := by
  have a := install b (loadAt b) r
  have e := install b (beforeAt b) (targets b r)
  change Through (initialLow b r) b.base b.d ∧ b.view (initialLow b r) (loadAt b)=r at a
  change Through (rawInput b r) b.base b.d ∧
    b.view (rawInput b r) (beforeAt b)=targets b r at e
  have p : Through (rawInput b r) (initialLow b r) (b.d+3) := by
    apply ForwardReach.backward (t:=beforeAt b)
    intro i l
    by_cases j : i≤b.d
    · exact (e.1.time _ i j).trans (a.1.time _ i j).symm
    rcases (show i=b.d+1 ∨ i=b.d+2 ∨ i=b.d+3 by omega) with k|k|k <;> subst i
    · exact congrArg (fun w : Frame => w.raw.a) e.2
    · exact congrArg (fun w : Frame => w.raw.b) e.2
    exact congrArg (fun w : Frame => w.raw.c) e.2
  refine ⟨e.1,?_,?_⟩
  · rw [←congrArg Frame.low a.2]
    exact same (p.time (loadAt b))
  rw [e.2]
  rfl

theorem finite (v : Frame) (b : Block) (r : Frame) (i : Nat) (l : b.d+5<i) :
    compile v b r i=false := by
  rw [compile,if_neg (by omega)]

theorem programmed (h : Line (output v) b) (r : Frame) :
    let x := compile v b r
    let z := steps x (start v)
    Through x (seed v) b.d ∧ load b z=r.low ∧
      (b.view z (beforeAt b)).targets=r.targets := by
  have a : Through (compile v b r) (passes (rawInput b r) (start v)) (b.d+5) := by
    intro i p
    rw [compile,if_pos p]
  have p := a.time (start v)
  rw [cancel] at p
  have e := raw_correct b r
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply ForwardReach.backward (t:=start v)
    rw [show steps (seed v) (start v)=b.base by rw [h.base];exact source _]
    exact fun i l => (p _ (by omega)).trans (e.1 i l)
  · unfold load Block.view
    rw [frame_same (p.time (loadAt b))]
    exact e.2.1
  rw [Block.view,frame_same (p.time (beforeAt b))]
  exact e.2.2

theorem choices_ok (h : Line (output v) b) (f g : Bool) (d : Pair) :
    let r := request b f g d
    let x := steps (compile v b r) (start v)
    (b.view x (beforeAt b)).targets=d ∧ address b x=f ∧ address b (steps x b.period)=g := by
  let r := request b f g d
  have a := programmed h r
  have p := h.prepared a.1
  dsimp only
  change _ ∧ address b (steps (compile v b r) (start v))=f ∧
    address b (steps (steps (compile v b r) (start v)) b.period)=g
  refine ⟨a.2.2,?_⟩
  unfold address
  rw [reload h.active p,a.2.1]
  simp [r,request,Dates.address,Frame.low,take,Dates.finish]
  generalize (planFor b).swap=s
  generalize (planFor b).toggle=t
  generalize (planFor b).bias=c
  cases f <;> cases g <;> cases s <;> cases t <;> cases c <;> decide

end Rule30.ForwardBroadcast
