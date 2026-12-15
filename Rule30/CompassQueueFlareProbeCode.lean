import Rule30.CompassQueueFlareProbeTest

/-! A finite patch with fixed tails and placement independent of
the physical bit being tested. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
open Pulse (Word)
open CTS (Program)
open Focus.Path (seed)
open ForwardLoom.Switch.Probe (site0)

variable {p : Program} (s : ProbePlan p)

def left := site0 s.ops s.ticks
def offset := ForwardLoom.Switch.Probe.shift s.ops s.ticks (seed p) (s.address+1)
def width := (↑(Fast.raw p).length+2-s.offset-s.left).toNat

theorem initial (e : Nat) (i : Int) (l : s.tap-↑s.ticks≤i) :
    s.start e i=(seed p).row e (i+s.offset) := by
  have g : s.start e i=(Focus.age (seed p) e).x
      (i+ForwardLoom.Switch.Probe.shift s.ops s.ticks (Focus.age (seed p) e) (s.address+1)) :=
    ForwardLoom.Switch.Probe.initial _ _ _ _ _ l
  rw [g,ForwardLoom.Switch.Probe.shift,Focus.location];rfl

theorem blank (e : Nat) (i : Int) (l : s.left+↑s.width≤i) : s.start e i=false := by
  have a : (seed p).tap (s.address+1)≤(seed p).d := by unfold Fast.Clock.tap;omega
  have g : (seed p).d≤↑(Fast.raw p).length+2 := (Focus.room _).1
  unfold width at l
  rw [initial _ _ _ (by
    unfold offset ForwardLoom.Switch.Probe.shift ForwardLoom.Switch.Probe.origin at l
    unfold tap;omega)]
  exact Focus.blank (seed p) _ (Focus.room _) _ _ (by omega)

theorem plate (e : Nat) : Base (s.start e) s.left 124 :=
  ForwardLoom.Switch.Probe.western _ _ _

def code (f : Word → ProbePlan p) : Encoding where
  left := (ForwardLoom.Switch.code (fun _ => []) (fun _ => .third)).left
  right := Watched.code.right
  start a := (f a).left
  data a := List.ofFn fun i : Fin (f a).width =>
    (f a).start (launch 0 a) ((f a).left+↑i.val)

theorem encoded (f : Word → ProbePlan p) (w : Word) :
    (code f).row w=(f w).start (launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [plate _ _ _ h]
    simp only [ForwardLoom.Switch.code,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn]
    apply Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f w).left+↑(i-(f w).left).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem installed (f : Word → ProbePlan p) (w : Word) :
    (code f).row w=((f w).clock (launch 0 w)).x := encoded f w

theorem exchange (u w : Word) (j : s.address=Focus.address u) :
    Copy.flip (run (s.start (launch 0 (u++false::w))) s.ticks) s.tap=
      run (s.start (launch 0 (u++true::w))) s.ticks := by
  rw [Focus.offset,←j]
  exact s.flip _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
