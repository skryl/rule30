import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffLink

/-!
Both operands occupy their own physical sites on a row with
zero exteriors. The common observation date, placement and size
bounds are independent of the assignment.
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

namespace Duplex
variable {α : Type} {h : Header α} {p : Nat}


def widthAt (h : Header α) (p : Nat) := h.boundary+(48*p+18886)+29
def date (h : Header α) (k p : Nat) := 12*(h.fee+3*p+976+(k+1))+5
def site (h : Header α) (k p : Nat) : Int := ↑(date h k p)-↑(widthAt h p-1:Nat)
def board (h : Header α) (k p : Nat) (r : α → Bool) (d e : Bool) :=
  (device h k p d).board r e

theorem top (h : Header α) (k p : Nat) (d : Bool) :
    (device h k p d).last=widthAt h p-1 := by
  rw [Kit.last,Kit.base,Kit.margin,device]
  dsimp only
  rw [extent]
  rfl

theorem clock (h : Header α) (k p : Nat) (d : Bool) :
    (device h k p d).time=date h k p := by
  rw [Kit.time,Kit.fee,device]
  dsimp only [Terminal.delay,Terminal.ticks]
  rw [width,phase,date]
  omega

theorem site_eq (h : Header α) (k p : Nat) (d : Bool) :
    (device h k p d).site=site h k p := by rw [Kit.site,clock,top];rfl

theorem polar (a : Tuned h k p) (d : Bool) : (device h k p d).polarity=false := by
  rw [Kit.polarity,Kit.pin,show (device h k p d).terminal.width=29 from extent _]
  exact a.operand d

theorem frames (h : Header α) (k p : Nat) (r : α → Bool) (d e : Bool) :
    (∀z : Int,0<z → board h k p r d e z=false) ∧
    (∀i : Nat,widthAt h p≤i → board h k p r d e (-↑i)=false) := by
  refine ⟨(device h k p d).east r e,?_⟩
  intro i u
  exact (device h k p d).west r e _ (by rw [top];unfold widthAt at *;omega)

theorem inputs (a : Tuned h k p) (r : α → Bool) (d e : Bool) :
    board h k p r d e (-↑(widthAt h p-2:Nat))=d ∧
    board h k p r d e (-↑(widthAt h p-1:Nat))=e := by
  let w := device h k p d
  have u : w.last=widthAt h p-1 := top h k p d
  have v : widthAt h p-2=h.boundary+(w.margin+27) := by
    unfold widthAt w Kit.margin device
    dsimp only;omega
  constructor
  · rw [board,Kit.negative,Kit.initial,if_pos
      (show widthAt h p-2<(device h k p d).last by rw [top];unfold widthAt;omega),v]
    exact (congrFun (w.cells r) _).trans ((w.pin 27).trans (a.input d))
  rw [board,←u]
  exact w.operand r e

theorem budget (a : Tuned h k p) (l : k≤8) :
    widthAt h p≤21495+12940*Tally.work h.formula+232*h.pins.length ∧
    date h k p≤13745+9144*Tally.work h.formula+156*h.pins.length := by
  have u := a.bound
  obtain ⟨w,q,-⟩ := Tally.estimates h.formula
  simp only [widthAt,date,Cascade.Header.boundary,Cascade.Header.fee,
    Cascade.Head.boundary,Cascade.Head.age,Flag.Stem.width,Flag.Stem.fee]
  omega

end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
