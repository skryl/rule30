import Rule30.LampStopCarrier29RimQuarterClock
import Rule30.LampStopCarrier29RimAdjustBoard

/-! The first arithmetic update controls the phase of the second register.
Both the next quotient and the next low bit are retained beyond that phase. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter
open Field.Crystal (film Piece)
open Rearm (Machine West)

/-- Delay after the first operation. Its control bit is the incoming parity. -/
def halfUp (k : Nat) := (k+1)/2
def contact (k : Nat) := 6543+58*halfUp k
def driver (s : RingScan.Tape) :=
  Rec.concat amplifier.testBit 5005 (Rec.concat rail.testBit 4214 s)

variable {x : Row} {n k t : Nat} {s : RingScan.Tape} {d b : Bool}

theorem traceFormula (k : Nat) :
    film idle (k/2+58+(54+(odd k).toNat)) (out (odd k))=
      march 11 (contact k) ++ detail (odd k) := by
  have h : k/2+(odd k).toNat=halfUp k := by
    unfold odd halfUp
    by_cases a : k%2=1
    · simp [a];omega
    simp [a];omega
  rw [out,march,turns (fun j => mode (11+j)) (fun i => mode_congr (by omega)) (by decide),
    show 58*(k/2+58+(54+(odd k).toNat))+47=contact k by unfold contact;omega]
  rfl

theorem extend (h : Machine x n k (driver s))
    (c : Piece (film bridge (k/2+58) (boosted (odd k)))
         (film idle (k/2+58+(54+(odd k).toNat)) (out (odd k))) 4214 rail) :
    Edge x (n+9219) 11 (contact k) (detail (odd k)) ∧ West x (n+9219)=s := by
  obtain ⟨u,g⟩ := segment h.space (feed h.live) h.west (boosts _ _)
  obtain ⟨v,e⟩ := segment (by omega) u g c
  rw [Nat.add_assoc] at v e
  rw [traceFormula,←Ruler.origin x] at v
  have z := rise (p:=11) (t:=0) (fun _ l => by omega) rfl (by unfold contact;omega) v
  rw [Nat.zero_add] at z
  exact ⟨z,e⟩

/-- The independently prepared phase adds one to the corrected half-count,
using the low bit at contact as the next carry. -/
def lowBit (d : Bool) (k : Nat) := d ^^ odd (halfUp k)
def lag (d : Bool) (k : Nat) := halfUp k/2+(d && odd (halfUp k)).toNat
def base (d : Bool) := if d then 6922 else 6980
def departure (d : Bool) (k : Nat) := base d+116*lag d k

theorem sum (d : Bool) (k : Nat) :
    2*lag d k+(lowBit d k).toNat=halfUp k+d.toNat := by
  unfold lag lowBit odd
  by_cases h : halfUp k%2=1
  · cases d <;> simp [h] <;> omega
  cases d <;> simp [h] <;> omega

theorem align (d : Bool) (k : Nat) :
    (shift d+contact k)%116=58*(lowBit d k).toNat ∧
    contact k+age (lowBit d k)=departure d k := by
  unfold departure lowBit shift contact lag age base odd
  by_cases h : halfUp k%2=1
  · cases d <;> simp [h] <;> omega
  cases d <;> simp [h] <;> omega

structure Report (x : Row) (n : Nat) (d : Bool) (k : Nat) : Prop where
  silent : ∀i<departure d k,trit x n i=beat (shift d+i)
  fresh : Shows (frame x (departure d k)) n (marker (odd k) (lowBit d k))

theorem gate (a : Edge x n 11 (contact k) (detail (odd k)))
    (l : 2≤n) (h : Band x n (shift d))
    (c : ∃cs,Field.Pair.Prime.parts (detail (odd k))
      (prior (lowBit d k)++marker (odd k) (lowBit d k)) cs 498 (phaseBit (lowBit d k))=true) :
    Report x (n+498) d k := by
  have u : ∀r<contact k,trit x n r=mode (shift d+r) := by
    intro r hr
    exact (a.prior _ hr).trans (mode_congr (by unfold shift;omega))
  obtain ⟨z,e⟩ := align d k
  have v := Band.enter l a.emit (h.quiet u) z c
  have len : (prior (lowBit d k)).length=age (lowBit d k) := by simp [prior]
  constructor
  · rw [←e]
    intro r hr
    by_cases p : r<contact k
    · exact h.steady u _ p
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : contact k≤r)
    have y := v i (by rw [List.length_append];omega)
    rw [List.getElem_append_left (by omega)] at y
    simp only [prior,List.getElem_map,List.getElem_range] at y
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact y.trans (beat_congr (by omega))
  rw [←e,Ruler.add]
  intro r h
  have y := v ((prior (lowBit d k)).length+r) (by rw [List.length_append];omega)
  rw [List.getElem_append_right (by omega),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at y
  simp only [len,
      Nat.add_sub_cancel_left] at y
  exact y

theorem Report.raw (h : Report x n d k) :
    frame x (departure d k) (1-↑n)=(!(lowBit d k)) ∧
    trit x n (departure d k)≠beat (shift d+departure d k) := by
  have u : trit x n (departure d k)=digit (lowBit d k) := by
    have a := h.fresh 0 (by cases odd k <;> cases lowBit d k <;> decide)
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at a
    exact a.trans (by generalize odd k=b;generalize lowBit d k=e;cases b <;> cases e <;> rfl)
  have e : beat (shift d+departure d k)=cold :=
    (beat_congr (p:=89) (by unfold shift departure base;cases d <;> simp <;> omega)).trans (by decide)
  rw [u,e]
  rw [Quad.Pulse.Beat.Toggle.trit] at u
  cases f : lowBit d k <;> rw [f] at u
  · exact ⟨(show ∀a b : Bool,triple a b=hot → b=true by decide) _ _ u,by decide⟩
  exact ⟨(show ∀a b : Bool,triple a b=warm → b=false by decide) _ _ u,by decide⟩

end Adjust.Quarter
end Rule30.LampStop.Carrier29.Rim
