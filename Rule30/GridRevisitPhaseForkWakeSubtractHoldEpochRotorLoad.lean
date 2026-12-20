import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorEdit
import Rule30.GridRevisitPhaseForkWakeSubtractHoldDistancePins

/-!
A blank exterior on both sides. A length-dependent 18-cell preimage
sets the physical register at the nominal epoch. The count and payload
do not enter the preimage. A single high to its west seeds higher stages.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
open LampStop.Octave.Half.Band (Idle)
open HiddenFollow.Pair (Bits)
open Arithmetic (Tape Agree)
open TrackSpool.Quotient.Delay hiding phase
open Dense (pivot mark)
open Ruler (frame)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

def Reg.bits (r : Reg) : Tape := fun i => r.seed.testBit (17-i)
def stock (t : Nat) (r : Reg) : Tape := fun i =>
  if i<18 then rewind (Dense.clock t) (mark t) r.bits i else decide (i=18)
def mount (x : Row) (j : Int) (p t : Nat) (r : Reg) : Row := fun i =>
  if i<pivot j then stock t r (pivot j-1-i).toNat else Dense.mount x j p t i
def base (t : Nat) (r : Reg) := flow (Dense.clock t) (mark t) (stock t r)

variable {x : Row} {j : Int} {p t k : Nat} {c : Bool} {r : Reg}

theorem prepared (h : Fetch.Signal x j p (t+34*(8*k)) c) (r : Reg) :
    Status (mount x j p t r) j t k c := by
  have a : Status (Dense.mount x j p t) j t k c := (Dense.mounted h).2
  refine a.congr ?_
  intro i l
  rw [mount,if_neg (by omega)]

theorem epoch (h : Status x j t k c) : Port (frame x (mark t)) (pivot j) k c := by
  constructor
  · intro i l
    obtain ⟨q,z,w⟩ := h.1 (mark t+i) (by unfold date;omega)
    rw [Ruler.add] at z
    refine ⟨q,z,?_⟩
    rw [w,Switch.drive,if_pos rfl,Dense.clock,Table.clock,Table.clock,
      show (Table.back (t+2438)+(mark t+i))%68=(25+i)%68 by unfold mark Table.back;omega]
  rw [←Ruler.add]
  exact h.2

theorem tape (x : Row) (j : Int) (p t : Nat) (r : Reg) :
    Time.west (mount x j p t r) (pivot j)=stock t r := by
  funext i
  rw [Time.west,mount,if_pos (by omega),show (pivot j-1-(pivot j-1-↑i)).toNat=i by omega]

theorem origin (h : Fetch.Signal x j p (t+34*(8*k)) c) (r : Reg) :
    Time.west (frame (mount x j p t r) (mark t)) (pivot j)=base t r := by
  have a : Idle (Dense.clock t) (mount x j p t r) (pivot j) (mark t) :=
    fun i l => (prepared h r).1 i (by unfold date;omega)
  rw [Delay.physical a,tape]
  rfl

theorem pins (t : Nat) (r : Reg) : Agree 18 (base t r) r.bits := by
  have z : Agree 18 (stock t r) (rewind (Dense.clock t) (mark t) r.bits) :=
    fun i l => if_pos l
  have a := (law (Dense.clock t) (mark t)).preserve z
  rwa [recover] at a

theorem loaded (h : Fetch.Signal x j p (t+34*(8*k)) c) (r : Reg) :
    Live (frame (mount x j p t r) (mark t)) (pivot j) k c r := by
  refine ⟨epoch (prepared h r),?_⟩
  intro i l
  have a := (congrFun (origin h r) (17-i)).trans (pins t r _ (by omega))
  rw [Time.west,Reg.bits,show 17-(17-i)=i by omega,
    show pivot j-1-↑(17-i:Nat)=pivot j-18+↑i by omega] at a
  exact a

theorem contact (h : Fetch.Signal x j p (t+34*(8*k)) c) (r : Reg)
    (m : Nat) (l : m≤k) :
    let y := mount x j p t r
    let i := pivot j+↑(date t m)-1
    let v := (r.roll m).during (decide (m<k))
    run y (date t m) (i+2)=decide (m<k) ∧
    run y (date t m+16) i=v.q ∧ run y (date t m+17) i=v.z := by
  have w := (loaded h r).repeat m l
  rw [←Ruler.add] at w
  have a := w.report
  simp only [←Ruler.add,show 0<k-m ↔ m<k by omega] at a
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [show pivot j+↑(date t m)-1+2=pivot j+1+↑(date t m) by omega]
    exact ((prepared h r).tick l).2
  · rw [show pivot j+↑(date t m)-1=pivot j-17+↑(date t m+16:Nat) by omega]
    exact a.1
  rw [show pivot j+↑(date t m)-1=pivot j-18+↑(date t m+17:Nat) by omega]
  exact a.2

open Distance (point phase nominal count)
def install (a b : Bits) (c : Bool) (n d : Nat) (r : Reg) :=
  mount (Distance.Alarm.cropped a b c n d [] (fun _=>false)) (point n) (phase n) (nominal n) r

variable (a b : Bits) (c : Bool) (n d : Nat) (r : Reg)

theorem active : Live (frame (install a b c n d r) (mark (nominal n)))
    (pivot (point n)) (count a b n d) c r :=
  loaded (Distance.Alarm.signal a b c n d [] (fun _=>false)) r

theorem blank (i : Int) (l : i<pivot (point n)-19 ∨ Distance.Alarm.wall n d≤i) :
    install a b c n d r i=false := by
  rcases l with l|l
  · rw [install,mount,if_pos (by omega),stock,if_neg (by omega),decide_eq_false (by omega)]
  have w : point n≤i := by unfold Distance.Alarm.wall at l;unfold point Half.source;omega
  rw [install,mount,if_neg (by unfold pivot;omega),Dense.east _ w,Distance.Alarm.cropped,
    if_neg (by omega)]

theorem operand (i : Nat) (h : i<Distance.jobs n) :
    install a b c n d r (Xor.operand i)=Distance.code a b c n i := by
  have l : point n≤Xor.operand i := by unfold point Half.source Xor.operand;omega
  rw [install,mount,if_neg (by unfold pivot;omega),Dense.east _ l,
    Distance.Alarm.cropped,if_pos (by unfold Xor.operand Distance.Alarm.wall;omega),
    ←Distance.slot a b c n d i h,Distance.load,Dense.east _ l]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
