import Rule30.DoubleTapePentExpand

/-!
Five simultaneous collisions over one stock boundary. The
resulting lanes have distinct phases, and the full lower tape
is available again at the same time in all five cases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Quad (shield base time cells)
open Two.Feedback Control Routing.Op Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {d : Nat} {x y : Row} {q : State}

private def pre := pack (fun i => stock 0 (-810+i)) 749
private def initial (q : State) := (pre ||| (110 <<< 749)) ||| (expanded q <<< 756)

private theorem placed (h : Impact d x y q) :
    Fits (shield d x) (-810) (756+length q) (initial q) := by
  have a : Fits (shield d x) (-810) 749 pre := by
    intro i hi
    rw [pre,pack_bit,decide_eq_true hi,Bool.true_and,h.low _ (by omega)]
  have b : Fits (shield d x) (-61) 7 110 := by
    intro i hi
    rw [Quad.shield,if_neg (by unfold Quad.cells;omega),h.1 _ (by omega),
      fill,if_neg (by omega),show (-61+↑i+54+7:Int).toNat=i by omega]
  have e : Fits (shield d x) (-54) (length q) (expanded q) := by
    intro i hi
    rw [Quad.shield,if_neg (by unfold Quad.cells;omega),h.2 i hi]
  exact (a.join b (pack_lt _ _)).join e
    (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt _ _) (by decide)) (by decide))

def wait (q : State) := [158,107,56,65,74][q.val]!
def place (q : State) := [582,638,694,696,698][q.val]!
def steps (q : State) := [65,70,75,74,73][q.val]!
private def walk (q : State) := Rule30.Stride.parse
  (["1133331133333333331331313333333333333133333333333333333333","3333331333333333333313333333333333333","13333333333333313333","1133333333333313333133331","13333333133333333333333333"][q.val]!)
private def front (q : State) := pack (fun i => stock (wait q) (-810+i)) (place q)
private def goal (q : State) := front q ||| (17 <<< place q)

private theorem params (q : State) :
    wait q≤158 ∧ (95+(-810+(place q:Int))+11*wait q)%101=90 ∧
    wait q+10*(steps q-1)=798-q.val ∧
    -810+(place q:Int)-9*↑(steps q-1:Nat)= -804+11*q.val := by
  decide +revert +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem checked (q : State) :
    Rule30.Stride.elapsed (walk q)=wait q ∧
    Rule30.Stride.checkSteps (goal q) (place q+5)
      (756+length q) (initial q) (walk q)=true := by decide +revert +kernel

private theorem impact (h : Impact d x y q) :
    Fits (frame (shield d x) (wait q)) (-810) (place q+5) (goal q) := by
  obtain ⟨eq,cert⟩ := checked q
  have result := Rule30.Stride.sound (r:=shield d x) (i:=-810)
    (fun j hj => (placed h j hj).symm) cert
  rw [eq] at result
  intro i hi
  rw [frame,show (-810:Int)+↑i+↑(wait q)= -810+↑(wait q)+↑i by omega]
  exact (result i hi).symm

private theorem Impact.early (h : Impact d x y q) (u : Nat) (lt : u≤wait q)
    (j : Int) (hi : j< -806) : frame (shield d x) u j=stock u j := by
  have bound := (params q).1
  rw [←Nat.zero_add u,←phase,Nat.zero_add]
  exact light_cone (fun _ _ _ => h.low _ (by omega))

theorem Impact.lane (h : Impact d x y q) :
    Lane .right (frame (shield d x) (wait q)) (wait q) (-810+(place q:Int)) := by
  obtain ⟨before,head⟩ := (impact h).split (pack_lt _ _)
  refine ⟨(params q).2.1,Stride.head head,?_⟩
  intro i hi
  rw [Bool.false_and,Bool.xor_false]
  by_cases lo : i< -810
  · exact h.early _ (Nat.le_refl _) _ (by omega)
  have e := before (i+810).toNat (by omega)
  rwa [front,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show (-810:Int)+↑(i+810).toNat=i by omega] at e

theorem Impact.arrive (h : Impact d x y q) : Arrival d x q := by
  obtain ⟨_,_,finish,home⟩ := params q
  refine Arrival.ofLane (n:=steps q-1+d) h.lane ?_
    (by unfold edge;omega) (by unfold cells leadIn;omega)
  intro u hu i hi
  rw [Nat.zero_add]
  exact h.early _ (by omega) i (by unfold cells at hi;omega)

theorem Impact.send (h : Impact d x y q) :
    Down (Five.Guarded.after x (time d) (cells d)) y ∧
    Mode (Five.Guarded.after x (time d) (cells d)) q := by
  refine ⟨Quad.Border.lower h.arrive.border ?_,h.arrive.next⟩
  intro i hi
  rw [shift,h.below _ (by unfold cells at hi;omega),show i+ -2+2=i by omega]

theorem send (h : Five.Held x (supply d y) (encode q)) :
    let z := Five.Guarded.after x (455+time d) (611+cells d)
    Down z y ∧ Mode z q := by
  have a := (opening (q:=q) (d:=d) (y:=y) h).send
  rw [Five.Guarded.after_after] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
