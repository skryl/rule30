import Rule30.CompassGrowthCounterCompareGuard
import Rule30.CompassGrowthCounterWaveSeed

/-!
Place a stationary receiver below an arbitrary later register test.
Displace the receiver by whole periods so the right edge also records
the age used by the stored-table reader. The inverse patch is a proof
device. SealSeed constructs the same launch from two boundary traces.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Queue.Flare (Base Socket terminal bit)
open Stop (detector fires)
open Ruler (frame)

structure Board where
  x : Row
  start : Nat
  delay : Nat
  depth : Nat
  top : Clock.Top x
  young : start≤delay

namespace Board
variable (b : Board)

def key := (13+103*b.delay+b.depth)-b.start
def station := 8*b.delay+11*(b.key*b.key)
def target := terminal b.station
def edge := b.target+↑b.depth
def offset := b.edge-↑b.delay

def destination : Row := fun i =>
  if i<Stop.left b.station then Queue.Flare.bit (18+(i-Stop.left b.station))
  else if i<terminal b.station then (48:Nat).testBit (i-Stop.left b.station).toNat
  else frame b.x b.delay (i-b.edge)

def seed := Queue.Flare.Back.prepare b.destination (b.edge+1) b.delay

theorem armed : Socket b.destination b.station := by
  apply Stop.Wave.below (Stop.socket b.station 0)
  intro i hi
  rw [Nat.add_zero] at hi
  simp only [destination,Stop.seed,Nat.add_zero,if_pos hi]

theorem high (i : Int) (h : -↑b.depth≤i) :
    b.destination (b.edge+i)=frame b.x b.delay i := by
  have a : Stop.left b.station+7=b.target := rfl
  have v : b.target≤b.edge+i := by unfold edge;omega
  change terminal b.station≤b.edge+i at v
  rw [destination,if_neg (by unfold target at a;omega),if_neg (by omega),
    show b.edge+i-b.edge=i by omega]

theorem received : b.destination b.target=frame b.x b.delay (-↑b.depth) := by
  have a := b.high _ (Int.le_refl _)
  rw [edge,Int.add_neg_cancel_right] at a
  exact a

theorem restored :
    run b.seed b.delay=b.destination ∧ ∀ i>b.offset+1, b.seed i=false := by
  have a : ∀ i≥b.edge+1, b.destination i=false := by
    intro i hi
    rw [show i=b.edge+(i-b.edge) by omega,b.high _ (by omega)]
    exact (b.top.after _).2 _ (by omega)
  have e := Queue.Flare.Back.earlier a b.delay
  exact ⟨e.1,fun i hi => e.2 i (by unfold offset at hi;omega)⟩

theorem wall {t : Nat} (h : t≤b.delay) :
    let k := (↑b.delay:Int)-↑t
    Base (run b.seed t) (Stop.left b.station-32*k) (18-71*k) := by
  have a : run (run b.seed t) (b.delay-t)=b.destination := by
    rw [←run_add,Nat.add_sub_of_le h,b.restored.1]
  have s := b.armed.1
  rw [←a] at s
  have e := Queue.Flare.Back.past s
  rw [show (↑(b.delay-t:Nat):Int)=↑b.delay-↑t by omega] at e
  exact e

theorem safe {t : Nat} (h : t≤b.delay) : ¬detector.fires (run b.seed t) := by
  rw [fires]
  apply (b.wall h).quiet
  · unfold Stop.left Queue.Flare.gate station
    omega
  unfold Stop.left Queue.Flare.gate
  omega

theorem lower : ∀ i<6,b.seed i=Queue.Flare.bit (12+i) := by
  intro i hi
  have a := b.wall (Nat.zero_le _)
  simp only [run] at a
  rw [a _ (by unfold Stop.left Queue.Flare.gate station;omega)]
  exact Queue.Flare.same (by unfold Stop.left Queue.Flare.gate station;omega)

theorem installed : ∀ i≥-↑b.depth, PhaseReader.atSite b.seed b.offset i=b.x i := by
  apply Stop.Wave.reverse_high (t:=b.delay) (b:=1)
  · intro i hi
    rw [PhaseReader.atSite,b.restored.2 _ (by omega)]
    exact (b.top.2 _ (by omega)).symm
  intro i hi
  rw [frame,PhaseReader.shift,b.restored.1,
    show b.offset+(i+↑b.delay)=b.edge+i by unfold offset;omega,b.high _ hi]

def onRay (t : Nat) := PhaseReader.atSite (run b.seed t) (b.offset+↑t)

theorem preserved (t : Nat) : ∀ i≥-↑b.depth, b.onRay t i=frame b.x t i := by
  intro i hi
  have h := Ruler.same b.installed t i hi
  rw [frame,PhaseReader.shift] at h
  rw [onRay,PhaseReader.atSite,show b.offset+↑t+i=b.offset+(i+↑t) by omega]
  exact h

end Board
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
