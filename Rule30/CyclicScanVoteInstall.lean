import Rule30.CyclicScanVoteRoute
import Rule30.CyclicScanEchoHeads

/-! Load a true scan into the chain and the all-time Meter.
Independent literal pairs, a separate priority bit and all scan
records may vary. On the Echo layout this also preserves every
complete generated pass before the live pulse meets the first voter. -/
namespace Rule30.CyclicScan.Vote
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def count (r m : Nat) (cs : List Pins) := links r (done (Gate.stage m) cs)
def origin (r m : Nat) (cs : List Pins) := east (count r m cs) cs
def extent (r m : Nat) (cs : List Pins) := origin r m cs+launch m+87
def seed (r : Nat) (cs : List Pins) (b : Bool) (w : Input) :=
  CyclicScan.Canal.load w (origin r w.length cs) (plate (count r w.length cs) b cs)
def arrival (r m : Nat) (cs : List Pins) (b : Bool) :=
  Choice.cycles (done (Gate.stage m) cs) (count r m cs) b

variable (r : Nat) (cs : List Pins) (b : Bool) (w : Input)

theorem far (r m : Nat) (cs : List Pins) : 2≤count r m cs := by
  unfold count links CyclicScan.Canal.length;omega

theorem handoff :
    let n := count r w.length cs
    Ready (run (seed r cs b w) (Gate.stage w.length)) (east n cs)
      (plate n b cs) (Gate.survives w) :=
  CyclicScan.Canal.handoff _ _ _

theorem bridge :
    Choice.Bridge (run (seed r cs b w)) (done (Gate.stage w.length) cs)
      (count r w.length cs) b :=
  (handoff r cs b w).bridge (room _ _) (far _ _ _)

theorem relay :
    let y := run (seed r cs b w)
    let n := count r w.length cs
    let t := done (Gate.stage w.length) cs
    y t (Choice.portAt n)=fold cs (Gate.survives w) ∧ y t (Choice.offset n)=b :=
  ⟨(handoff r cs b w).arrive.2.2,(bridge r cs b w).face.real⟩

theorem detect :
    (∃ t, Meter.alarm (run (seed r cs b w)) t) ↔ b=true ∨ fold cs (Gate.survives w)=false :=
  ((handoff r cs b w).route (room _ _) (far _ _ _)).1

theorem first (i : Nat) :
    CyclicScan.Canal.first (run (seed r cs b w)) i ↔
      (b=true ∨ fold cs (Gate.survives w)=false) ∧ i=26*arrival r w.length cs b+73 :=
  ((handoff r cs b w).route (room _ _) (far _ _ _)).2.1 i

theorem safe :
    Echo.Protected (run (seed r cs b w)) (origin r w.length cs-149) w := by
  intro t j h
  have e := CyclicScan.Canal.above w (origin r w.length cs)
    (plate (count r w.length cs) b cs)
    t (j+(origin r w.length cs-149)+2) (by omega)
  rw [show j+(origin r w.length cs-149)+2+147-origin r w.length cs=j by omega] at e
  exact e

theorem repeated (k : Nat) (v : List Bool) :
    let p := Echo.install (k*(encode v).length) (encode v)
    Echo.Sequence v (run (seed r cs b p)) (origin r p.length cs-149) k :=
  (safe _ _ _ _).ready.sequence

theorem start : Lower (seed r cs b w) 41 11 :=
  (bridge r cs b w).past 0 (by unfold done Gate.stage;omega)

def code (r : Nat) (parse : List Bool → List Pins × Bool × Input) : Encoding where
  left := CyclicScan.Canal.left
  right := HiddenTile.Station.code.right
  start := fun _ => 42
  data := fun v =>
    let c := parse v
    List.ofFn fun i : Fin (extent r c.2.2.length c.1-42).toNat =>
      seed r c.1 c.2.1 c.2.2 (42+↑i.val)

theorem encoded (parse : List Bool → List Pins × Bool × Input) (v : List Bool) :
    let c := parse v
    (code r parse).row v=seed r c.1 c.2.1 c.2.2 := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  generalize parse v=c
  rcases c with ⟨ps,z,p⟩
  dsimp only
  split
  · rename_i l
    simp only [Period.read,CyclicScan.Canal.left,List.get_eq_getElem,List.length_ofFn,
      List.getElem_ofFn]
    rw [CyclicScan.Canal.background,←start,show (41:Int)-↑(42-i-1).toNat=i by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (42:Int)+↑(i-42).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  have a : 42≤extent r p.length ps := by
    unfold extent origin east Choice.portAt CyclicScan.Canal.contact CyclicScan.Canal.base launch
    omega
  rw [seed,CyclicScan.Canal.load,
    if_neg (by unfold extent at *;unfold Gate.lip launch at *;omega),raw,
    if_neg (by unfold extent at *;omega),if_neg (by unfold extent at *;omega)]
  simp only [HiddenTile.Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,
    List.getElem_ofFn]
  change (HiddenTile.tile false).testBit _=(HiddenTile.tile false).testBit
    ((i+147-origin r p.length ps-launch p.length)%26).toNat
  apply congrArg ((HiddenTile.tile false).testBit)
  unfold extent at *;omega

end Rule30.CyclicScan.Vote
