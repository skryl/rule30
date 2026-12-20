import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorPins

/-!
No finite deadline is needed. A single fixed input runs every stage
forever. Clearing one address cell at initialization changes its idle
suffix to a physical terminal packet after 135 times the address in
epochs. All three repeated arithmetic bits and the higher taps share
the same stock and timing.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Open
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open TrackSpool.Quotient.Delay
open LampStop.Octave.Half.Band (Idle)
open Loop (port)
open Ruler (frame)
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000

def time : Nat := 52651
def first : Nat := 55318
def fit (x : Row) (r : Reg) : Row := fun i =>
  if i<port then stock time r (port-1-i).toNat else x i
def idle (c : Bool) (r : Reg) := fit (Loop.dormant c 0) r
def load (k : Nat) (c : Bool) (r : Reg) := fit (Loop.program k c 0) r
def stage (x : Row) := frame x first

variable {x : Row} {k m : Nat} {c : Bool} {r : Reg}

theorem wired (x : Row) (r : Reg) (i : Int) (l : port≤i) : fit x r i=x i := by
  rw [fit,if_neg (by omega)]

theorem pin (k : Nat) (c : Bool) (r : Reg) :
    idle c r (query 0 (4*k))=true ∧ put (idle c r) (query 0 (4*k)) false=load k c r := by
  have q : port≤query 0 (4*k) := by unfold port query home;omega
  obtain ⟨g,z⟩ := Loop.pin k c 0
  constructor
  · rw [idle,wired _ _ _ q,g]
  rw [load,←z,idle]
  funext i
  by_cases l : i<port
  · rw [put,if_neg (by omega),fit,fit,if_pos l,if_pos l]
  simp only [put,fit,if_neg l]

theorem exterior (c : Bool) (r : Reg) (i : Int) (l : i<port-19 ∨ home 0 1≤i) :
    idle c r i=if i<port then false else (record false).testBit ((i-3159).toNat%12226) := by
  rcases l with l|l
  · rw [idle,fit,if_pos (by omega),stock,if_neg (by omega),decide_eq_false (by omega),if_pos (by omega)]
  have u : port≤i := by unfold port;unfold home at l;omega
  rw [idle,wired _ _ _ u,Loop.background _ _ _ (Or.inr l),if_neg (by unfold ray;unfold port at u;omega),
    if_neg (by omega)]

theorem before {n : Nat} (h : Loop.Drive x 0 n) :
    Idle (Dense.clock time) x port n := by
  intro i l
  obtain ⟨q,v,e⟩ := h i l
  refine ⟨q,v,?_⟩
  change HiddenFollow.Phase.eff q=Table.clock (603+0+i) at e
  rw [e,Dense.clock,Table.clock,Table.clock,
    show (603+0+i)%68=(Table.back (time+2438)+i)%68 by unfold time Table.back;omega]

theorem seed (h : Loop.Drive (fit x r) 0 first) :
    Time.west (stage (fit x r)) port=base time r := by
  have z : Time.west (fit x r) port=stock time r := by
    funext i
    rw [Time.west,fit,if_pos (by omega),show (port-1-(port-1-↑i)).toNat=i by omega]
  rw [stage,Delay.physical (before h),z]
  rfl

theorem runTower (h : Loop.Drive (fit x r) 0 (first+272*m)) :
    (tower time r).On (stage (fit x r)) port m := by
  constructor
  · intro i l
    obtain ⟨q,v,e⟩ := h (first+i) (by omega)
    rw [Ruler.add] at v
    refine ⟨q,v,?_⟩
    change HiddenFollow.Phase.eff q=Table.clock (603+0+(first+i)) at e
    rw [e,free,Switch.drive,if_pos rfl,Table.clock,Table.clock,
      show (603+0+(first+i))%68=(25+i)%68 by unfold first;omega]
  dsimp only [tower]
  exact seed (fun i l => h i (by omega))

theorem forever (c : Bool) (r : Reg) (m : Nat) :
    (tower time r).On (stage (idle c r)) port m :=
  runTower ((Loop.driver c 0 _).congr (wired _ _))

theorem running (c : Bool) (r : Reg) (m : Nat) :
    Strip (frame (idle c r) (first+272*m)) (port-18) 18 (r.roll m).seed := by
  rw [Ruler.add]
  apply (forever c r m).low (r:=r) _ m (by omega)
  dsimp only [tower]
  exact Rotor.pins time r

theorem armed (k : Nat) (c : Bool) (r : Reg) :
    let s := stage (load k c r)
    Live s port (135*k) c r ∧ (tower time r).On s port (135*k) := by
  have f : Loop.Incoming (load k c r) k c 0 := (Loop.incoming k c 0).congr (wired _ _)
  obtain ⟨_,d,g⟩ := f
  rw [show Loop.due k-0=first+272*(135*k) by unfold Loop.due first;omega] at d g
  have a : (tower time r).On (stage (load k c r)) port (135*k) := runTower d
  refine ⟨⟨⟨a.1,?_⟩,?_⟩,a⟩
  · rw [Ruler.add] at g
    exact g
  have b : Arithmetic.Agree 18 (tower time r).seed r.bits := by
    dsimp only [tower]
    exact Rotor.pins _ _
  have z := a.low b 0 (by omega)
  rw [Nat.mul_zero,Ruler.origin] at z
  exact z

theorem finish (k : Nat) (c : Bool) (r : Reg) :
    let y := frame (load k c r) (first+272*(135*k))
    let s := r.roll (135*k)
    y (port-18)=s.z ∧ y (port-17)=s.q ∧ y (port-14)=s.g ∧
    run y 16 (port-1)=s.q ∧ run y 17 (port-1)=s.z := by
  have v := (armed k c r).1.repeat (135*k) (Nat.le_refl _)
  rw [Nat.sub_self] at v
  have e := v.report
  rw [Ruler.add]
  refine ⟨v.read.1,v.read.2.1,v.read.2.2,?_,?_⟩
  · rw [show port-1=port-17+↑(16:Nat) by omega]
    exact e.1
  rw [show port-1=port-18+↑(17:Nat) by omega]
  exact e.2

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Open
