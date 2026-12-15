import Rule30.DoubleTapeStationTap
import Rule30.DoubleTapeThreeEndRun

/-! A guarded packet controls a three-state instruction on the
period-101 background. Site −1 selects a rotation or a transposition,
and sites −8 and −7 carry the old program counter. The physical
packet bit enables the chosen instruction. The resulting east lane
delivers the new trit directly to the stationary controller. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
open Ruler Receiver.Wave.Dispatch Routing.Op
abbrev PC := Three.State
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false
set_option exponentiation.threshold 1024

def rotate (a : PC) : PC := ⟨(a.val+1)%3,by omega⟩
def swap (a : PC) : PC := if a=0 then 0 else if a=1 then 2 else 1
def apply (p : Bool) (a : PC) (q : Bool) :=
  if q then if p then swap a else rotate a else a

def code (p : Bool) (a : PC) :=
  56225-32768*(!p).toNat-256*(decide (a=1)).toNat-512*(decide (a=2)).toNat
def feed (p : Bool) (a : PC) (y : Row) : Row := fun i =>
  if i< -16 then Three.base y (i+2) else (code p a).testBit (i+16).toNat
def Hit (x y : Row) (p : Bool) (a : PC) (q u : Bool) :=
  LeftEq x (feed p a y) ∧ Fits x 0 305 (packet q u)

def pc (x : Row) : PC := if !x (-8) then 1 else if !x (-7) then 2 else 0

variable {x y : Row} {p q u : Bool} {a : PC}

theorem Hit.read (h : Hit x y p a q u) :
    x (-1)=p ∧ x (-8)=decide (a≠1) ∧ x (-7)=decide (a≠2) ∧ pc x=a ∧ x 0=q := by
  have r := h.2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,(Receiver.Wave.Dispatch.pattern q u).1] at r
  have e (p : Bool) (a : PC) :
      (code p a).testBit 15=p ∧ (code p a).testBit 8=decide (a≠1) ∧
      (code p a).testBit 9=decide (a≠2) ∧
      (if !(code p a).testBit 8 then 1 else if !(code p a).testBit 9 then 2 else 0)=a :=
    by decide +revert +kernel
  rw [pc,h.1 (-1) (by decide),h.1 (-8) (by decide),h.1 (-7) (by decide)]
  exact ⟨(e p a).1,(e p a).2.1,(e p a).2.2.1,(e p a).2.2.2,r⟩

theorem Hit.low (h : Hit x y p a q u) (j : Int) (hi : j< -16) :
    Three.shield x j=stock 0 j := by
  rw [Three.shield]
  split
  · rfl
  rw [h.1 _ (by omega),feed,if_pos hi]
  have e := (Three.base.full y).1 (j+406).toNat (by omega)
  rwa [Three.stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show (-404:Int)+↑(j+406).toNat=j+2 by omega,
    show (-406:Int)+↑(j+406).toNat=j by omega] at e

def groundPins := pack (fun i => stock 0 (-406+i)) 390
def pins (p : Bool) (a : PC) (q u : Bool) :=
  (groundPins ||| (code p a <<< 390)) ||| (packet q u <<< 406)

theorem Hit.placed (h : Hit x y p a q u) :
    Fits (Three.shield x) (-406) 711 (pins p a q u) := by
  have f : Fits (Three.shield x) (-406) 390 groundPins := by
    intro i hi
    rw [groundPins,pack_bit,decide_eq_true hi,Bool.true_and,h.low _ (by omega)]
  have b : Fits (Three.shield x) (-16) 16 (code p a) := by
    intro i hi
    rw [Three.shield,if_neg (by omega),h.1 _ (by omega),feed,if_neg (by omega),
      show (-16+↑i+16:Int).toNat=i by omega]
  have e : Fits (Three.shield x) 0 305 (packet q u) := by
    intro i hi
    rw [Three.shield,if_neg (by omega),h.2 i hi]
  have lt (p : Bool) (a : PC) : (code p a <<< 390)<2^406 := by
    decide +revert +kernel
  exact (f.join b (pack_lt _ _)).join e
    (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt _ _) (by decide)) (lt _ _))

def idx (p : Bool) (a : PC) (q : Bool) := 6*p.toNat+2*a.val+q.toNat
def lag (p : Bool) (a : PC) (q : Bool) :=
  [164,103,103,102,72,174,134,194,103,122,72,103][idx p a q]!
def place (p : Bool) (a : PC) (q : Bool) :=
  [213,278,278,289,316,204,240,186,278,271,316,278][idx p a q]!
def steps (p : Bool) (a : PC) (q : Bool) :=
  [23,29,29,29,32,22,26,20,29,27,32,29][idx p a q]!

theorem parameters (p : Bool) (a : PC) (q : Bool) :
    lag p a q≤194 ∧ (95+(-406+(place p a q:Int))+11*lag p a q)%101=90 ∧
    lag p a q+10*steps p a q=Three.edge (apply p a q) ∧
    -406+(place p a q:Int)-9*steps p a q= -400+11*(apply p a q).val := by
  decide +revert +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem table (p : Bool) (a : PC) (q u : Bool) :
    let v := pins p a q u
    let t := lag p a q
    let b := place p a q
    let w := evolve v t
    b+5+2*t≤711 ∧
    LowEq w (pack (fun i => stock t (-406+i)) b) b ∧
    LowEq (w >>> b) 17 5 := by decide +revert +kernel

theorem Hit.first (h : Hit x y p a q u) :
    Lane .right (frame (Three.shield x) (lag p a q)) (lag p a q) (-406+place p a q) ∧
    Clean (Three.shield x) 0 (lag p a q) (-404) := by
  obtain ⟨bound,align,_,_⟩ := parameters p a q
  obtain ⟨wide,before,head⟩ := table p a q u
  refine ⟨⟨align,Stride.head ?_,?_⟩,?_⟩
  · intro i hi
    have e := head.read i hi
    rw [Nat.testBit_shiftRight] at e
    rw [show (-406:Int)+↑(place p a q)+↑i= -406+↑(place p a q+i:Nat) by omega]
    exact (Receiver.Wave.Dispatch.read h.placed _ _ (by omega)).trans e
  · intro i hi
    rw [Bool.false_and,Bool.xor_false]
    by_cases lo : i< -406
    · rw [←Nat.zero_add (lag p a q),←phase,Nat.zero_add]
      exact light_cone (fun _ _ _ => h.low _ (by omega))
    have e := (Receiver.Wave.Dispatch.read h.placed (lag p a q) (i+406).toNat (by omega)).trans
      (before.read _ (by omega))
    rwa [pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-406:Int)+↑(i+406).toNat=i by omega] at e
  intro v hv i hi
  rw [←phase]
  exact light_cone (fun _ _ _ => h.low _ (by omega))

theorem Hit.arrive (h : Hit x y p a q u) : Three.Arrival x (apply p a q) :=
  Three.Arrival.ofLane h.first.1 h.first.2 (parameters p a q).2.2.1 (parameters p a q).2.2.2

theorem Hit.send (h : Hit x y p a q u) :
    Three.Down (run x 404) y ∧ Three.Mode (run x 404) (apply p a q) := by
  refine ⟨h.arrive.lower ?_,h.arrive.next⟩
  intro i hi
  rw [shift,h.1 _ (by omega),feed,if_pos (by omega),show i+ -2+2=i by omega]

theorem Hit.physical (h : Hit x y p a q u) :
    Three.read (run x 404)=apply (x (-1)) (pc x) (x 0) := by
  rw [h.send.2.readout,h.read.1,h.read.2.2.2.1,h.read.2.2.2.2]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
