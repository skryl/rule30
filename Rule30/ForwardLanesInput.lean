import Rule30.ForwardLanesLink
import Rule30.ForwardLanesEdit

/-!
The initial command pair, both initial target bits and a spare E
are free at one selected station. All synchronization and link
equations with earlier stations survive the initialization.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardBroadcast (Line)
open ForwardWall (Through)

def raw (b : Block) (r : Frame) :=
  passes (b.store (loadAt b) r.tape) (loadAt b)

def compile (v : Frame) (b : Block) (r : Frame) : Tape := fun j =>
  if j≤b.d+5 then passes (raw b r) (ForwardBroadcast.start v) j else false

def request (b : Block) (f g : Bool) (d : Pair) (e : Bool) : Frame :=
  let s := dates b
  let a := f ^^ s.left
  let w := g ^^ (s.mix b.power && a) ^^ s.right
  ⟨⟨a,w,d.left,d.right⟩,e⟩

variable {b : Block} {v : Frame}

theorem finite (v : Frame) (b : Block) (r : Frame) (i : Nat) (l : b.d+5<i) :
    compile v b r i=false := by
  rw [compile,if_neg (by omega)]

theorem programmed (h : Line (ForwardBroadcast.output v) b) (r : Frame) :
    let x := compile v b r
    Through x (ForwardBroadcast.seed v) b.d ∧
    b.view (steps x (ForwardBroadcast.start v)) (loadAt b)=r := by
  have a : Through (compile v b r) (passes (raw b r) (ForwardBroadcast.start v)) (b.d+5) := by
    intro i p
    rw [compile,if_pos p]
  have p := a.time (ForwardBroadcast.start v)
  rw [cancel] at p
  have e := ForwardBroadcast.install b (loadAt b) r
  dsimp only
  refine ⟨?_,?_⟩
  · apply ForwardReach.backward (t:=ForwardBroadcast.start v)
    rw [show steps (ForwardBroadcast.seed v) (ForwardBroadcast.start v)=b.base by
      rw [h.base];exact ForwardBroadcast.source _]
    exact fun i l => (p _ (by omega)).trans (e.1 i l)
  rw [Block.view,frame_same (p.time (loadAt b))]
  exact e.2

theorem choices_ok (h : Line (ForwardBroadcast.output v) b) (f g : Bool) (d : Pair) (e : Bool) :
    let r := request b f g d e
    let x := steps (compile v b r) (ForwardBroadcast.start v)
    one b x 0=f ∧ two b x 0=g ∧ high (load b x)=d ∧
    high (mid b x)=d.toggle f ∧ high (result b x)=(d.toggle f).toggle g ∧
    (load b (steps x b.period)).c=((d.toggle f).toggle g).left := by
  let r := request b f g d e
  let x := steps (compile v b r) (ForwardBroadcast.start v)
  have a := programmed h r
  have p : Through x b.base b.d := h.prepared a.1
  have w := (operation h.active p).2.2.1
  have j : load b x=r.raw := congrArg Frame.raw a.2
  have y : (dates b).main (load b x).a=f ∧
      (dates b).other b.power (load b x).a (load b x).b=g := by
    rw [j]
    simp [r,request,Schedule.main,Schedule.other,Bool.xor_assoc,Bool.xor_comm,
      Bool.xor_left_comm]
  have c : high (load b x)=d := by rw [j];rfl
  have u : high (mid b x)=d.toggle f := by rw [w.2.2.1,c,y.1]
  have i : high (result b x)=(d.toggle f).toggle g := by
    rw [w.2.2.2.1,u,w.1,w.2.1,y.2]
  dsimp only [one,two,state,Block.visits,Place.visit]
  rw [Nat.mul_zero,steps]
  exact ⟨y.1,y.2,c,u,i,(saved h.active p).trans (congrArg Pair.left i)⟩

end Rule30.ForwardLanes
