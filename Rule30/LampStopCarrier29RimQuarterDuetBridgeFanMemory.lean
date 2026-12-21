import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanAnswer

/-! A stationary, self-timed table lookup. Each independent
two-bit entry occupies four cells with total relative lag 150. The
input popcount selects an entry. Storage uses only the table and
input length. The first answer reveals the first operand and the
next unused cell contains the second operand. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Memory

abbrev Entry := Bool × Bool
abbrev Table := List Entry

def literal (d : Entry) : Nat → Bool
  | 0 => d.1
  | 1 => d.2
  | 2 => !d.1
  | _ => !d.2

def cells (a : Table) : Cells := fun i =>
  match a[i/4]? with
  | none => true
  | some d => literal d (i%4)

def pack (a : Table) (m : Nat) := List.replicate (23*m) (true,true) ++ a
def memory (a : Table) (m : Nat) := cells (pack a m)
def slots (w : List Bool) := List.replicate (34*w.length) true ++ copies 150 w ++
  List.replicate (19*w.length) false
def index (w : List Bool) := 4*(23*w.length+w.count true)
def board (a : Table) (w : List Bool) (fire : Bool) :=
  Board.seed (memory a w.length) (slots w) fire

variable {a : Table} {w : List Bool} {i j : Nat}

theorem entry (a : Table) (h : j<a.length) (l : i<4) :
    cells a (4*j+i)=literal a[j] i := by
  rw [cells,show (4*j+i)/4=j by omega,show (4*j+i)%4=i by omega,List.getElem?_eq_getElem h]

theorem price (a : Table) (h : j≤a.length) : address (cells a) (4*j)=150*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have f {i : Nat} := entry (i:=i) a (j:=j) (by omega)
    have r := f (i:=0) (by decide)
    rw [Nat.add_zero] at r
    rw [Nat.mul_succ 4,address,address,address,address,ih (by omega),r,
      f (i:=1) (by decide),f (i:=2) (by decide),f (i:=3) (by decide),Nat.mul_succ]
    have y : ∀d : Entry, 150*j+(38-(literal d 0).toNat)+(38-(literal d 1).toNat)+
        (38-(literal d 2).toNat)+(38-(literal d 3).toNat)=150*j+150 := by
      rintro ⟨p,q⟩
      cases p <;> cases q <;> simp [literal] <;> omega
    exact y _

theorem length (w : List Bool) : (slots w).length=203*w.length := by
  simp only [slots,List.length_append,Rim.width,List.length_replicate]
  omega

theorem weight (w : List Bool) :
    3416*w.length+(slots w).count true=150*(23*w.length+w.count true) := by
  simp [slots,List.count_append,List.count_replicate,Rim.tally]
  omega

theorem bounded (h : w.count true<a.length) :
    23*w.length+w.count true<(pack a w.length).length := by
  simp only [pack,List.length_append,List.length_replicate]
  omega

theorem timing (h : w.count true<a.length) :
    3416*w.length+(slots w).count true=address (memory a w.length) (index w) := by
  rw [weight,memory,index,price _ (Nat.le_of_lt (bounded h))]

theorem read (h : w.count true<a.length) :
    memory a w.length (index w)=a[w.count true].1 ∧
    memory a w.length (index w+1)=a[w.count true].2 := by
  have f {i : Nat} := entry (i:=i) _ (bounded h)
  have r := f (i:=0) (by decide)
  have s := f (i:=1) (by decide)
  have g : (pack a w.length)[23*w.length+w.count true]'(bounded h)=a[w.count true] := by
    simp [pack,List.getElem_append_right,Nat.add_sub_cancel_left]
  rw [Nat.add_zero,g] at r
  rw [g] at s
  exact ⟨r,s⟩

theorem active (h : w.count true<a.length) :
    Arrival (board a w true) 2 23 (6+29*address (memory a w.length) (index w)) := by
  rw [←timing h]
  exact Board.active _ (length w)

theorem reached (h : w.count true<a.length) :
    Response (board a w true) (date (index w)) a[w.count true].1 := by
  rw [←(read h).1]
  exact (Board.stocked _ _ _).response (Board.stocked _ _ _) (Board.quiet _ (length w)) (active h)

theorem silent (a : Table) (w : List Bool) (t : Nat) : ¬answer (run (board a w false) t) :=
  (Board.stocked _ _ _).quiet (Board.quiet _ (length w)) t

theorem answerAt (h : w.count true<a.length) (fire b : Bool) (t : Nat) :
    Response (board a w fire) t b ↔ fire=true ∧ t=date (index w) ∧ b=a[w.count true].1 := by
  cases fire
  · exact ⟨fun q => (silent _ _ t q.here).elim,fun y => by cases y.1⟩
  refine ⟨fun q => ⟨rfl,q.unique (reached h)⟩,?_⟩
  rintro ⟨_,rfl,rfl⟩
  exact reached h

theorem left (a : Table) (w : List Bool) (fire : Bool) (r : Int)
    (e : r≤ -2-↑(3741*(4*(23*w.length+a.length)):Nat)) :
    board a w fire r=Board.west Board.ordinary (-r-2).toNat := by
  apply Board.left _ _ _ e
  intro j l
  have u : (pack a w.length).length≤j/4 := by
    simp only [pack,List.length_append,List.length_replicate]
    omega
  rw [memory,cells,List.getElem?_eq_none u]

theorem right (a : Table) (w : List Bool) (fire : Bool) (r : Int)
    (e : 19+↑(145145*w.length:Nat)≤r) : board a w fire r=Wall.eastern 0 r :=
  Board.right _ _ (length w) _ (by rw [length];omega)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Memory
end Rule30.LampStop.Carrier29.Rim
