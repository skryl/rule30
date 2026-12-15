import Rule30.DoubleTapeThreeAlarm

/-!
A stationary branch on a live eastern cell. No choice of command
depends on the observed bit. Both possible returns use 404 ticks,
deliver the same lower tape and expose the same input interface.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
open Ruler Receiver.Wave.Dispatch Routing.Op
open Rule30.Plan.Packed (pack pack_lt pack_bit ones ones_bit)
set_option Elab.async false
set_option exponentiation.threshold 1024

def code : Nat := 456879
def make (y : Row) : Row := fun i =>
  if i< -19 then base y i else code.testBit (i+19).toNat

def Drive (x : Row) :=
  ∀ i : Int, -406≤i → i< -2 →
    x i=if i< -21 then stock 0 i else code.testBit (i+21).toNat

def state (q : Bool) : State := if q then 2 else 1
def sample (x : Row) := run x 11 11
def sense (x : Row) := run x 9 11 && (run x 9 12 || run x 9 13)

variable {x y : Row} {q b : Bool} {n : Nat}

theorem make.pins (h : Pins x n y) : Pins (make x) (404+n) (make y) := by
  intro i lo hi
  rw [make,make]
  split
  · exact Loop.load.pins _ _ _ (by decide : 404≤2*404) h i lo hi
  rfl

theorem drive (l : Down x (make y)) : Drive x := by
  intro i lo hi
  have e := l (i+2) (by omega)
  rw [shift,show i+2+ -2=i by omega,make] at e
  split at e
  · have v := (base.full y).1 (i+406).toNat (by omega)
    rw [stockWord,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-404:Int)+↑(i+406).toNat=i+2 by omega,
      show (-406:Int)+↑(i+406).toNat=i by omega] at v
    rw [if_pos (by omega),e,v]
  rw [if_neg (by omega),e,show i+2+19=i+21 by omega]

theorem Drive.pre (d : Drive x) (i : Int) (hi : i< -21) : shield x i=stock 0 i := by
  rw [shield]
  split
  · rfl
  rw [d _ (by omega) (by omega),if_pos hi]

theorem live (h : Mode x 1) : sample x=sense x := by
  have a : frame x 9 0=false := h.later 2 (by decide)
  have c : frame x 9 1=true := h.later 3 (by decide)
  change frame x (9+2) 0=(frame x 9 2 && (frame x 9 3 || frame x 9 4))
  rw [Ruler.add,show 2=1+1 by decide,Ruler.add,tick,tick,tick,tick]
  change (frame x 9 0 ^^ (frame x 9 1 || frame x 9 2) ^^
    ((frame x 9 1 ^^ (frame x 9 2 || frame x 9 3)) ||
     (frame x 9 2 ^^ (frame x 9 3 || frame x 9 4))))=_
  rw [a,c]
  cases frame x 9 2 <;> cases frame x 9 3 <;> cases frame x 9 4 <;> decide

theorem reset (h : Mode x 2) : sample x=false :=
  (Quick.reveal h.now 11 2 (by decide +kernel)).trans (by decide +kernel)

theorem branch (h : Mode x (state q)) : sample x=(!q && sense x) := by
  cases q
  · exact live h
  exact reset h

private def pin := pack (fun i => stock 0 (-406+i)) 385 ||| (code <<< 385)
private def rawPin (s : State) := pin ||| (raw s <<< 404)
private def nine := (evolve (rawPin 1) 9 &&& ones 404) ||| (8 <<< 404)
private def fixed := evolve nine 2 &&& ones 406
private def eleven (b : Bool) := fixed ||| (b.toNat <<< 406)
def lag (b : Bool) : Nat := if b then 62 else 93
def place (b : Bool) : Nat := if b then 325 else 287
def rounds (b : Bool) : Nat := if b then 33 else 30
private def lead (b : Bool) := pack (fun i => stock (lag b) (-406+i)) (place b)
private def target (b : Bool) := lead b ||| (17 <<< place b)
private def path (b : Bool) := Rule30.Stride.parse
  (if b then "3333333313333313331" else "3333333333333333333333313333")

theorem params (b : Bool) :
    lag b≤93 ∧ (95+(-406+(place b:Int))+11*lag b)%101=90 ∧
    lag b+10*rounds b=edge (state b) ∧
    -406+(place b:Int)-9*rounds b= -400+11*(state b).val := by
  decide +revert +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem table (b : Bool) :
    11+Rule30.Stride.elapsed (path b)=lag b ∧
    Rule30.Stride.checkSteps (target b) (place b+5) 407 (eleven b) (path b)=true := by
  decide +revert +kernel

private theorem stride {v a t m : Nat} {s : List Bool} (h : Fits x (-406) n v)
    (len : Rule30.Stride.elapsed s=t)
    (ok : Rule30.Stride.checkSteps a m n v s=true) : Fits (frame x t) (-406) m a := by
  have r := Rule30.Stride.sound (r:=x) (i:=-406) (fun i hi => (h i hi).symm) ok
  rw [len] at r
  intro i hi
  rw [frame,show (-406:Int)+↑i+↑t= -406+↑t+↑i by omega]
  exact (r i hi).symm

private theorem placed {s : State} (d : Drive x) (h : Mode x s) :
    Fits (shield x) (-406) (404+width s) (rawPin s) := by
  have f : Fits (shield x) (-406) 385 (pack (fun i => stock 0 (-406+i)) 385) := by
    intro i hi
    rw [pack_bit,decide_eq_true hi,Bool.true_and,d.pre _ (by omega)]
  have a : Fits (shield x) (-21) 19 code := by
    intro i hi
    rw [shield,if_neg (by omega),d _ (by omega) (by omega),if_neg (by omega),
      show (-21+↑i+21:Int).toNat=i by omega]
  exact (f.join a (pack_lt _ _)).join
    (h.copy (y:=shield x) (fun _ _ => if_neg (by omega))).now
    (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt _ _) (by decide)) (by decide))

set_option maxRecDepth 6000 in
private theorem atEleven (d : Drive x) (h : Mode x 1) :
    Fits (frame (shield x) 11) (-406) 407 (eleven (sample x)) := by
  have low : Fits (frame (shield x) 9) (-406) 404 (evolve (rawPin 1) 9 &&& ones 404) := by
    intro i hi
    rw [Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true]
    exact Quick.reveal (placed d h) 9 i
      (Nat.lt_of_lt_of_le hi (by decide +kernel))
  have high := (h.copy (y:=shield x) (fun _ _ => if_neg (by omega))).later
  have g : Fits (frame (shield x) 9) (-406) 408 nine := low.join high
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : ones 404<2^404))
  have a : Fits (frame (shield x) 11) (-406) 406 fixed := by
    intro i hi
    rw [fixed,Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true]
    rw [show 11=9+2 by decide,Ruler.add]
    exact Quick.reveal g 2 i (Nat.lt_of_lt_of_le hi (by decide +kernel))
  have f : Fits (frame (shield x) 11) 0 1 (sample x).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,←shield.high _ _ _ (by decide)]
    change sample x=_
    cases sample x <;> decide
  exact a.join f (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : ones 406<2^406))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem impact (d : Drive x) (h : Mode x (state q)) :
    Fits (frame (shield x) (lag (sample x))) (-406) (place (sample x)+5)
      (target (sample x)) := by
  cases q
  · obtain ⟨eq,cert⟩ := table (sample x)
    have u := stride (atEleven d h) rfl cert
    rw [←Ruler.add,eq] at u
    exact u
  rw [reset h]
  exact stride (s:=Rule30.Stride.parse "3333333333333333333333333333333")
    (placed d h) (by decide) (by decide +kernel)

theorem Drive.first (d : Drive x) (h : Mode x (state q)) :
    Lane .right (frame (shield x) (lag (sample x))) (lag (sample x))
      (-406+place (sample x)) ∧ Clean (shield x) 0 (lag (sample x)) (-404) := by
  obtain ⟨bound,align,_,_⟩ := params (sample x)
  have low (u : Nat) (lt : u≤lag (sample x)) (j : Int) (hi : j< -404+2) :
      frame (shield x) u j=stock u j := by
    rw [←Nat.zero_add u,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => d.pre _ (by omega))
  obtain ⟨before,head⟩ := (impact d h).split (pack_lt _ _)
  refine ⟨⟨align,Stride.head head,?_⟩,?_⟩
  · intro i hi
    rw [Bool.false_and,Bool.xor_false]
    by_cases lo : i< -406
    · exact low _ (Nat.le_refl _) _ (by omega)
    have e := before (i+406).toNat (by omega)
    rwa [lead,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-406:Int)+↑(i+406).toNat=i by omega] at e
  intro u hu i hi
  rw [Nat.zero_add]
  exact low _ (by omega) i hi

theorem Drive.arrive (d : Drive x) (h : Mode x (state q)) :
    Arrival x (state (sample x)) :=
  Arrival.ofLane (n:=rounds (sample x)) (d.first h).1 (d.first h).2
    (params _).2.2.1 (params _).2.2.2

theorem send (l : Down x (make y)) (h : Mode x (state q)) :
    Down (run x 404) y ∧ Mode (run x 404) (state (sample x)) := by
  have a := (drive l).arrive h
  refine ⟨a.lower ?_,a.next⟩
  intro i hi
  rw [l i (by omega),make,if_pos (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
