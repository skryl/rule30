import Rule30.Quad.TapPhase

/-!
Use site 15 as the low bit of a freely initialized half-row. All other
sites on its left are fixed. One physical step is 272 applications of
the right-moving update to the integer with a fixed low block appended.
The literal block is checked by calibration at the input 1.
-/
namespace Rule30.Quad.Tap
open Compact (AtRead Suffix drive processor)
open Station (Ready)
open Packet (Has evolve)
open Plan.Packed (join)

def block : Nat :=
  0x092aea0b58847e128f84d12aa0b42ae1554dbb53aacd34f046c67e80a91455492f57
def next (a : Nat) := evolve (join 1 272 block a) 272

def seed (a : Nat) : Row := fun j =>
  if j≤0 then wire (-j).toNat else
    if j<15 then pre.testBit (j-1).toNat else a.testBit (j-15).toNat

variable {x y : Row} {a b t : Nat} {r : Int}

theorem prepared (a : Nat) : Window (seed a) := by
  constructor
  · intro i
    rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),show (1+↑i-1:Int).toNat=i by omega]

theorem word (a : Nat) : Suffix (seed a) 15 a := by
  intro i
  rw [seed,if_neg (by omega),if_neg (by omega),show (15+↑i-15:Int).toNat=i by omega]

theorem Window.same (h : Window x) (d : Window y) (j : Int) (lo : j<15) :
    x j=y j := by
  by_cases e : j≤0
  · rw [show j=0-↑(-j).toNat by omega,h.left,d.left]
  rw [show j=1+↑(j-1).toNat by omega,←h.front _ (by omega),←d.front _ (by omega)]

theorem unique (h : Window x) (s : Suffix x 15 a) : x=seed a := by
  funext j
  by_cases lo : j<15
  · exact h.same (prepared _) j lo
  rw [show j=15+↑(j-15).toNat by omega,←s,←word]

theorem Window.control (h : Window x) :
    ∀ i<19, run x i 0=(0x7e017:Nat).testBit i := by
  intro i hi
  have d := Probe.trace h.left (show 0<15 by decide)
    (Motion.restrict (member h) (read_check _)) i hi
  simpa only [listen,Motion.words,List.getElem_ofFn] using d

def byParts (a : Nat) :=
  let z := drive (join 1 14 pre a) 0x7e017 19
  drive (Compact.fromSample z) Probe.pattern 16 >>> 14

theorem parts (h : Window x) (s : Suffix x 15 a) :
    Suffix (run x 272) 15 (byParts a) := by
  have s0 := Suffix.prepend (j:=1) (n:=14) s h.front
  have s1 := Suffix.script (j:=0) s0 h.control
  obtain ⟨q,s2⟩ := h.read.1.finish s1
  have v := q.left
  rw [←Station.fixed] at v
  have w (i : Nat) (hi : i<16) := (Probe.ready v q.data).2 i (by omega)
  have s3 := Suffix.script (j:=0) s2 w
  rw [←run_add,←run_add,show 19+237+16=272 by rfl] at s3
  intro i
  rw [byParts,Nat.testBit_shiftRight,s3,show (0:Int)+1+↑(14+i)=15+↑i by omega]

theorem agreement (h : Suffix x r a) (d : Suffix y r b)
    (same : ∀ i≥r+↑t, run x t i=run y t i) : ∀ i≥r, x i=y i := by
  intro i hi
  apply Classical.byContradiction
  intro diff
  have ne : x≠y := fun e => diff (congrFun e i)
  have emptyBeyond {z : Row} {w : Nat} (e : Suffix z r w) (j : Int)
      (hj : j>r+↑w.log2) : z j=false := by
    rw [show j=r+↑(j-r).toNat by omega,←e]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))
  have upper (j : Int) (hj : j>r+↑a.log2+↑b.log2) : x j=y j := by
    rw [emptyBeyond h j (by omega),emptyBeyond d j (by omega)]
  obtain ⟨k,f⟩ := exists_rightmost ne upper
  have le : i≤k := Int.le_of_not_gt (fun e => diff (f.2 _ e))
  exact (f.after t).1 (same _ (by omega))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem calibration : byParts 1=next 1 := by decide +kernel

theorem Window.block_bits (h : Window x) : Has x (-257) 272 block := by
  let z := seed 1
  let y : Row := fun j => (join 1 272 block 1).testBit (j+257).toNat
  let p := Center.Reverse.word z (-257) 272
  have w : Has z (-257) 272 p := fun i hi => Center.word_bit _ _ hi
  have d := Suffix.prepend (j:=(-257)) (n:=272) (word 1) w
  have g : Suffix y (-257) (join 1 272 block 1) := by
    intro i
    unfold y
    rw [show ((-257:Int)+↑i+257).toNat=i by omega]
  have e : Suffix (run z 272) 15 (Tap.next 1) := by rw [←calibration];exact parts (prepared 1) (word 1)
  have f : Suffix (run y 272) 15 (Tap.next 1) := g.after 272
  have q : ∀ j≥(-257:Int), z j=y j := by
    apply agreement d g (t:=272)
    intro j hj
    rw [show j=15+↑(j-15).toNat by omega,←e,←f]
  have bits : Has y (-257) 272 block :=
    (Has.split (n:=272) (m:=1) (g.cut (272+1))).1
  intro i hi
  unfold z at q
  rw [h.same (prepared 1) _ (by omega),q _ (by omega)]
  exact bits i hi

theorem step_word (h : Window x) (s : Suffix x 15 a) :
    Suffix (run x 272) 15 (next a) :=
  (Suffix.prepend (j:=(-257)) (n:=272) s h.block_bits).after 272

end Rule30.Quad.Tap
