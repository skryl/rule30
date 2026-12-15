import Rule30.DoubleTapeThreeCards

/-!
A rank-three transfer from the five-packet register to the stationary
trit. It uses 39 preparation ticks, then one 404-tick approach.
The output trit has the same origin and the next tape is arbitrary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
open Two.Feedback Control Routing.Op Ruler
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false
set_option exponentiation.threshold 512

def lower (y : Row) : Row := fun i =>
  if i< -10 then base y (i-16) else (307:Nat).testBit (i+10).toNat
def supply (y : Row) := Dense.load commands (lower y)

def Impact (x y : Row) (q : State) :=
  (∀ i< -18, x i=lower y (i+18)) ∧ Fits x (-18) (length q) (expanded q)

variable {x y : Row} {q : State} {n : Nat}

theorem supply.pins (h : Pins x n y) : Pins (supply x) (445+n) (supply y) := by
  have e : Pins (lower x) (388+n) (lower y) := by
    intro i lo hi
    rw [lower,lower]
    split
    · exact Receiver.Wave.Dispatch.Loop.load.pins _ _ _ (by decide : 404≤2*404)
        h _ (by omega) (by omega)
    rfl
  rw [show 445+n=19*commands.length+(388+n) by rw [show commands.length=3 by rfl];omega]
  exact Dense.pins safe e

theorem Impact.low (h : Impact x y q) (j : Int) (hi : j< -28) :
    shield x j=stock 0 j := by
  rw [shield]
  split
  · rfl
  rw [h.1 _ (by omega),lower,if_pos (by omega)]
  have e := (base.full y).1 (j+406).toNat (by omega)
  rwa [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show (-404:Int)+↑(j+406).toNat=j+18-16 by omega,
    show (-406:Int)+↑(j+406).toNat=j by omega] at e

private def pre := pack (fun i => stock 0 (-406+i)) 378
private def initial (q : State) := (pre ||| (307 <<< 378)) ||| (expanded q <<< 388)

private theorem placed (h : Impact x y q) :
    Fits (shield x) (-406) (388+length q) (initial q) := by
  have a : Fits (shield x) (-406) 378 pre := by
    intro i hi
    rw [pre,pack_bit,decide_eq_true hi,Bool.true_and,h.low _ (by omega)]
  have b : Fits (shield x) (-28) 10 307 := by
    intro i hi
    rw [shield,if_neg (by omega),h.1 _ (by omega),lower,if_neg (by omega),
      show (-28+↑i+18+10:Int).toNat=i by omega]
  have e : Fits (shield x) (-18) (length q) (expanded q) := by
    intro i hi
    rw [shield,if_neg (by omega),h.2 i hi]
  exact (a.join b (pack_lt _ _)).join e
    (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt _ _) (by decide)) (by decide))

def wait (q : State) := [74,43,42][q.val]!
def place (q : State) := [294,332,343][q.val]!
def steps (q : State) := [32,35,35][q.val]!
private def walk (q : State) := Rule30.Stride.parse
  (["33333133313333333333333333","133333333333333","1333333333331133"][q.val]!)
private def front (q : State) := pack (fun i => stock (wait q) (-406+i)) (place q)
private def goal (q : State) := front q ||| (17 <<< place q)

private theorem params (q : State) :
    wait q≤74 ∧ (95+(-406+(place q:Int))+11*wait q)%101=90 ∧
    wait q+10*steps q=edge q ∧
    -406+(place q:Int)-9*steps q= -400+11*q.val := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem checked (q : State) :
    Rule30.Stride.elapsed (walk q)=wait q ∧
    Rule30.Stride.checkSteps (goal q) (place q+5)
      (388+length q) (initial q) (walk q)=true := by decide +revert +kernel

private theorem impact (h : Impact x y q) :
    Fits (frame (shield x) (wait q)) (-406) (place q+5) (goal q) := by
  obtain ⟨eq,cert⟩ := checked q
  have result := Rule30.Stride.sound (r:=shield x) (i:=-406)
    (fun j hj => (placed h j hj).symm) cert
  rw [eq] at result
  intro i hi
  rw [frame,show (-406:Int)+↑i+↑(wait q)= -406+↑(wait q)+↑i by omega]
  exact (result i hi).symm

theorem Impact.arrive (h : Impact x y q) : Arrival x q := by
  obtain ⟨bound,align,finish,home⟩ := params q
  have low (u : Nat) (lt : u≤wait q) (j : Int) (hi : j< -404+2) :
      frame (shield x) u j=stock u j := by
    rw [←Nat.zero_add u,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => h.low _ (by omega))
  obtain ⟨before,head⟩ := (impact h).split (pack_lt _ _)
  refine Arrival.ofLane (b:=-406+(place q:Int)) (n:=steps q)
    ⟨align,Stride.head head,?_⟩ ?_ finish home
  · intro i hi
    rw [Bool.false_and,Bool.xor_false]
    by_cases lo : i< -406
    · exact low _ (Nat.le_refl _) _ (by omega)
    have e := before (i+406).toNat (by omega)
    rwa [front,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-406:Int)+↑(i+406).toNat=i by omega] at e
  intro u hu i hi
  rw [Nat.zero_add]
  exact low _ (by omega) i hi

theorem Impact.send (h : Impact x y q) : Down (run x 404) y ∧ Mode (run x 404) q := by
  refine ⟨h.arrive.lower ?_,h.arrive.next⟩
  intro i hi
  rw [shift,h.1 _ (by omega),lower,if_pos (by omega),show i+ -2+18-16=i by omega]

theorem send (h : Five.Held x (supply y) (label q)) :
    Down (run x 443) y ∧ Mode (run x 443) q := by
  have a : Impact (run x 39) y q := expanded_card (y:=lower y) h
  rw [show 443=39+404 by decide,Rule30.run_add]
  exact a.send

theorem live {s : Script} (h : Five.Held x (supply (tape s 0)) (label q)) :
    Live (run x 443) s 0 q := send h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
