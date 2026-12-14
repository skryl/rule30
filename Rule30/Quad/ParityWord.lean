import Rule30.Quad.Parity

/-!
For both even and odd integers the whole stationary row returns as
the next seed. Site 2 is the low bit. No intermediate stop or reset
is needed for this equality.
-/
namespace Rule30.Quad.Parity
open Compact (Suffix drive processor)
open Packet (Has evolve)
open Plan.Packed (join)

def block : Nat :=
  0x7b27ae4fb597441b536af95bab82ac780a8c689992d39d37852f5a54757368e5db60
def next (a : Nat) := evolve (join 1 272 block a) 272

def seed (a : Nat) : Row := fun j =>
  if j≤0 then wire (-j).toNat else if j=1 then false else a.testBit (j-2).toNat

variable {x y : Row} {a b : Nat}

theorem prepared (a : Nat) : Window (seed a) := by
  constructor
  · intro i
    rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
  simp [seed]

theorem word (a : Nat) : Suffix (seed a) 2 a := by
  intro i
  rw [seed,if_neg (by omega),if_neg (by omega),show (2+↑i-2:Int).toNat=i by omega]

theorem Window.same (h : Window x) (d : Window y) (j : Int) (lo : j<2) :
    x j=y j := by
  by_cases e : j=1
  · rw [e,h.low,d.low]
  rw [show j=0-↑(-j).toNat by omega,h.left,d.left]

theorem unique (h : Window x) (s : Suffix x 2 a) : x=seed a := by
  funext j
  by_cases lo : j<2
  · exact h.same (prepared _) j lo
  rw [show j=2+↑(j-2).toNat by omega,←s,←word]

def byParts (a : Nat) :=
  let z := drive (join 1 1 0 a) 1 1
  drive (Compact.fromSample z) Probe.pattern 34 >>> 1

theorem parts (h : Window x) (s : Suffix x 2 a) :
    Suffix (run x 272) 2 (byParts a) := by
  have first : Has x 1 1 0 := by
    intro i hi
    rw [show i=0 by omega]
    simpa using h.low.symm
  have s0 := Suffix.prepend (j:=1) (n:=1) s first
  have s1 := Suffix.script (j:=0) (c:=1) (t:=1) s0
    (fun i hi => by rw [show i=0 by omega];exact h.first)
  obtain ⟨q,s2⟩ := h.read.1.finish s1
  have v := q.left
  rw [←Station.fixed] at v
  have w (i : Nat) (hi : i<34) := (Probe.ready v q.data).2 i (by omega)
  have s3 := Suffix.script (j:=0) s2 w
  rw [←run_add,←run_add,show 1+237+34=272 by rfl] at s3
  exact s3.shift

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem calibration : byParts 0=next 0 := by decide +kernel

theorem Window.block_bits (h : Window x) : Has x (-270) 272 block := by
  let y : Row := fun j => (join 1 272 block 0).testBit (j+270).toNat
  let p := Center.Reverse.word (seed 0) (-270) 272
  have w : Has (seed 0) (-270) 272 p := fun i hi => Center.word_bit _ _ hi
  have d := Suffix.prepend (j:=(-270)) (n:=272) (word 0) w
  have g : Suffix y (-270) (join 1 272 block 0) := by
    intro i
    unfold y
    rw [show ((-270:Int)+↑i+270).toNat=i by omega]
  have e : Suffix (run (seed 0) 272) 2 (Parity.next 0) := by
    rw [←calibration];exact parts (prepared 0) (word 0)
  have f : Suffix (run y 272) 2 (Parity.next 0) := g.after 272
  have q : ∀ j≥(-270:Int), seed 0 j=y j := by
    apply Tap.agreement d g (t:=272)
    intro j hj
    rw [show j=2+↑(j-2).toNat by omega,←e,←f]
  have bits : Has y (-270) 272 block :=
    (Has.split (n:=272) (m:=1) (g.cut (272+1))).1
  intro i hi
  rw [h.same (prepared 0) _ (by omega),q _ (by omega)]
  exact bits i hi

theorem step_word (h : Window x) (s : Suffix x 2 a) :
    Suffix (run x 272) 2 (next a) :=
  (Suffix.prepend (j:=(-270)) (n:=272) s h.block_bits).after 272

theorem step (a : Nat) : run (seed a) 272=seed (next a) :=
  unique (prepared a).next (step_word (prepared a) (word a))

theorem injective (e : next a=next b) : a=b := by
  have z : ∀ i≥(2:Int), seed a i=seed b i := by
    apply Tap.agreement (word a) (word b) (t:=272)
    intro i _
    rw [step,step,e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word,word,z _ (by omega)]

end Rule30.Quad.Parity
