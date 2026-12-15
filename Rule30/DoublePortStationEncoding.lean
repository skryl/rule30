import Rule30.DoublePortStationGate
import Rule30.DoublePortLive
import Rule30.DoubleEncoding

/-!
Finite encodings of the three signed layouts. All reuse Double.input.
The controlled gate prefixes its three independent input bits. The
left exterior is blank for the sequential reader, alternating for
the stationary reader. The right exterior is always blank.
-/
namespace Rule30.Double.Depth.Signed
open Ruler
open Mask (Table)

private structure Block where
  x : Row
  start : Int
  size : Nat

private def blank : Period := ⟨[false],by decide⟩

private def emit (left : Period) (f : List Bool → Block) : Encoding where
  left := left
  right := blank
  start w := (f w).start
  data w := List.ofFn fun i : Fin (f w).size => (f w).x ((f w).start+↑i.val)

private theorem expanded (left : Period) (f : List Bool → Block) (w : List Bool)
    (lo : ∀ i<(f w).start, (f w).x i=left.read ((f w).start-i-1).toNat)
    (hi : ∀ i≥(f w).start+↑(f w).size, (f w).x i=false) :
    (emit left f).row w=(f w).x := by
  funext i
  simp only [Encoding.row,emit,List.length_ofFn]
  split
  · exact (lo _ ‹_›).symm
  split
  · rw [List.get_eq_getElem,List.getElem_ofFn,show (f w).start+↑(i-(f w).start).toNat=i by omega]
  rw [hi i (by omega)]
  simp [blank,Period.read]

private def signedBlock (w : List Bool) : Block :=
  let u := Double.parse w
  let n := budget (bits u.1 u.2).length+128*back u.1 u.2
  ⟨install u.1 u.2,-↑n,n+30⟩

def encoder := emit blank signedBlock

variable (m : Table) (s : State)

theorem prepare : encoder.row (Double.input m s)=install m s := by
  rw [encoder,expanded]
  · simp only [signedBlock,Double.parse_input]
  · simp only [signedBlock,Double.parse_input]
    intro i l
    have e := extent m s 0
    rw [Nat.mul_zero,origin,Nat.add_zero] at e
    rw [e _ l]
    simp [blank,Period.read]
  simp only [signedBlock,Double.parse_input]
  intro i l
  have e := right m s 0
  rw [Nat.mul_zero,origin] at e
  exact e _ (by omega)

theorem encode_report (h n : Nat) (e : (bits m s).length≤h) :
    report (encoder.row (Double.input m s)) h n=(Mask.atTime m s n).tag := by
  rw [prepare,report_exact m s h e]

namespace Station

private def stripes : Period := ⟨[true,false],by decide⟩

private theorem stripe_read (n : Nat) : stripes.read n=decide (n%2=0) := by
  have a : ∀ i : Fin 2, stripes.bits.get i=decide (i.val=0) := by decide
  exact a ⟨n%2,by omega⟩

private abbrev Mode := Option (Bool × Bool × Bool)

private def board (m : Table) (s : State) (c : Mode) : Row :=
  match c with
  | none => world m s
  | some (g,p,q) => panel m s g p q

private def stationBlock (m : Table) (s : State) (c : Mode) : Block :=
  ⟨board m s c,1-↑(gap m s),2*gap m s+span m s+30⟩

private theorem west (c : Mode) (i : Int) (e : i<1-↑(gap m s)) :
    board m s c i=stripes.read (1-↑(gap m s)-i-1).toNat := by
  rw [stripe_read]
  have a := timing m s
  match c with
  | none =>
    rw [board,world,if_pos (by omega),Timer.stripe]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  | some (g,p,q) =>
    rw [board,panel,if_neg (by omega),if_pos (by omega),Timer.stripe]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

private theorem east (c : Mode) (i : Int)
    (e : i≥1-↑(gap m s)+↑(2*gap m s+span m s+30:Nat)) :
    board m s c i=false := by
  have a : tip m s 0<i := by unfold tip baseSite;omega
  match c with
  | none => exact (tip_at m s 0).2 _ a
  | some (g,p,q) => exact (panel_tip m s g p q 0).2 _ a

private def baseBlock (w : List Bool) :=
  stationBlock (Double.parse w).1 (Double.parse w).2 none

private def controlBlock : List Bool → Block
  | g::p::q::w => stationBlock (Double.parse w).1 (Double.parse w).2 (some (g,p,q))
  | w => baseBlock w

def encoder := emit stripes baseBlock
def controlled := emit stripes controlBlock

theorem prepare : encoder.row (Double.input m s)=world m s := by
  rw [encoder,expanded]
  · simp only [baseBlock,Double.parse_input,stationBlock,board]
  · simp only [baseBlock,Double.parse_input,stationBlock]
    exact west m s none
  simp only [baseBlock,Double.parse_input,stationBlock]
  exact east m s none

theorem prepare_gate (g p q : Bool) :
    controlled.row (g::p::q::Double.input m s)=panel m s g p q := by
  rw [controlled,expanded]
  · simp only [controlBlock,Double.parse_input,stationBlock,board]
  · simp only [controlBlock,Double.parse_input,stationBlock]
    exact west m s (some (g,p,q))
  simp only [controlBlock,Double.parse_input,stationBlock]
  exact east m s (some (g,p,q))

theorem encode_report (n : Nat) :
    sense (run (encoder.row (Double.input m s)) (64*n)) (tip m s (64*n))
      (bits m s).length=some (Mask.atTime m s n).tag := by
  rw [prepare,exact_report]

theorem encode_gate (g p q : Bool) (n : Nat) :
    let x := controlled.row (g::p::q::Double.input m s)
    run x (2*half m s+1) 1=(g ^^ (p || q)) ∧
    sense (run x (64*n)) (tip m s (64*n)) (bits m s).length=some (Mask.atTime m s n).tag := by
  rw [prepare_gate]
  exact ⟨(write m s g p q).2.2.2,panel_report m s g p q n⟩

end Station
end Rule30.Double.Depth.Signed
