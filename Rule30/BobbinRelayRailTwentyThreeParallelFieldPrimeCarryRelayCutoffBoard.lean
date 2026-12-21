import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffPad
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeInput
import Rule30.RingCompile

/-!
A finite board with zero exteriors. Only the last occupied
ray can depend on the operand. All earlier cells are constants
or uncomplemented copies from the weighted and compact inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Rule30.Complexity
open Positive (Pin)
open Cascade (Header)
variable {α : Type}

structure Kit (α : Type) where
  header : Header α
  terminal : Terminal
  cutoff : Nat
  pads : Nat

namespace Kit
variable {w : Kit α}

def score (w : Kit α) (r : α → Bool) := Flag.score r w.header.formula w.header.pins
def high (w : Kit α) (r : α → Bool) := decide (w.cutoff≤w.score r)
def fee (w : Kit α) := w.header.fee+3*w.pads
def margin (w : Kit α) := 48*w.pads+18886
def base (w : Kit α) := w.header.boundary+w.margin
def last (w : Kit α) := w.base+(w.terminal.width-1)
def time (w : Kit α) := w.terminal.delay w.fee w.cutoff-2
def site (w : Kit α) : Int := ↑w.time-↑w.last

def stock (w : Kit α) := tape (plates w.pads) (w.terminal.stock w.fee w.cutoff)
def source (w : Kit α) (r : α → Bool) :=
  Cascade.Head.source r w.header.formula w.header.pins w.stock
def shifted (w : Kit α) (r : α → Bool) := steps (w.source r) 2

def initial (w : Kit α) (r : α → Bool) (d : Bool) : Tape :=
  fun i => if i<w.last then w.shifted r i else if i=w.last then d else false

def board (w : Kit α) (r : α → Bool) (d : Bool) :=
  RingScan.row (w.initial r d)

def load (w : Kit α) (i : Nat) := fillTrace Switch.two w.stock i
def polarity (w : Kit α) := w.load (w.margin+(w.terminal.width-1))

theorem cells (w : Kit α) (r : α → Bool) :
    drop (w.shifted r) w.header.boundary=w.load := by
  have l := Cascade.Head.depth w.header.formula w.header.pins
  rw [shifted,source,Cascade.Header.boundary,Flag.warm
    (Cascade.Head.launch _ _ _ _).pulses (by omega)]
  rw [(Cascade.Head.shape _ _ _).endAt]
  rfl

theorem endRay (w : Kit α) (r : α → Bool) : w.shifted r w.last=w.polarity := by
  rw [last,base,Nat.add_assoc]
  exact congrFun (w.cells r) _

theorem east (w : Kit α) (r : α → Bool) (d : Bool) (z : Int) (e : 0<z) :
    w.board r d z=false := RingScan.blank _ _ e

theorem negative (w : Kit α) (r : α → Bool) (d : Bool) (i : Nat) :
    w.board r d (-↑i)=w.initial r d i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]

theorem west (w : Kit α) (r : α → Bool) (d : Bool) (i : Nat) (l : w.last<i) :
    w.board r d (-↑i)=false := by
  rw [negative,initial,if_neg (by omega),if_neg (by omega)]

theorem operand (w : Kit α) (r : α → Bool) (d : Bool) : w.board r d (-↑w.last)=d := by
  rw [negative,initial,if_neg (by omega),if_pos rfl]

theorem projection (w : Kit α) (p : Pin α) (z : Int) :
    ∃q : Pin α,∀r,w.board r (Positive.load r p) z=Positive.load r q := by
  by_cases e : 0<z
  · exact ⟨.z,fun r => w.east r _ z e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases q : w.last<i
  · exact ⟨.z,fun r => w.west r _ i q⟩
  by_cases t : i=w.last
  · subst i; exact ⟨p,fun r => w.operand r _⟩
  have early (r : α → Bool) (d : Bool) : w.board r d (-↑i)=w.shifted r i := by
    rw [negative,initial,if_pos (by omega)]
  by_cases l : i<w.header.boundary
  · obtain ⟨f,g⟩ := Cascade.Head.positive w.header.formula w.header.pins i l
    exact ⟨f,fun r => (early r _).trans (g r w.stock)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  obtain ⟨f,g⟩ : ∃f : Pin α,∀r,w.load j=Positive.load r f := Flag.constant _
  exact ⟨f,fun r => (early r _).trans ((congrFun (w.cells r) j).trans (g r))⟩

end Kit

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
