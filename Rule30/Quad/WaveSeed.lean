import Rule30.Quad.WaveCarry

/-! Fixed periodic backgrounds for a leading gate and a register
with unboundedly many more gates. The result of the two leading
writes locates the first carry below the command. -/
namespace Rule30.Quad.Wave
open Ruler Packet Glider

def seed (s : Bits) (w : List Bool) : Row := fun j =>
  if 0≤j then Mode.lead.raw.testBit j.toNat
  else if -4≤j then s.pack.testBit (j+4).toNat
  else if a : (-5-j).toNat<w.length then w[(-5-j).toNat] else wall j

variable (s : Bits) (w : List Bool)

theorem seed_left : Left (seed s w) (w.length+4) := by
  intro j hj
  rw [seed,if_neg (by omega),if_neg (by omega),dif_neg (by omega)]

theorem seed_payload (i : Nat) (h : i<w.length) : seed s w (-5-↑i)=w[i] := by
  simp [seed,show ¬0≤-5-(i:Int) by omega,show ¬-4≤-5-(i:Int) by omega,
    show (-5-(-5-(i:Int))).toNat=i by omega,h]

theorem seed_bits : cells (seed s w) (-1)=s := by
  apply unpack
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem seed_head (n : Nat) : Has (seed s w) 0 n Mode.lead.raw := by
  intro i hi
  simp [seed]

set_option maxRecDepth 6000 in
theorem seed_upper : Fixed (seed s w) (-1) 1024 := by
  have period : evolve Mode.lead.raw 1024=Mode.lead.raw := by decide +kernel
  intro k hk
  have a := after (seed_head s w (k.toNat+1+2*1024)) 1024
    (m:=k.toNat+1) (Nat.le_refl _) k.toNat (by omega)
  rw [period,show (0:Int)+↑k.toNat=k by omega] at a
  rw [←a,seed,if_pos (by omega)]

def start : Tape := ⟨seed s w,w.length+4,seed_left s w,seed_upper s w⟩

theorem lead : Track (start s w).row (-1) .lead 1024 := by
  have o : Open (seed s w) (-1) .lead := seed_head s w _
  refine ⟨o,⟨?_,seed_upper s w⟩,by decide⟩
  have f : frame (seed s w) 1024 (-1)=(!seed s w (-1)) := by
    simpa only [cells, Mode.finish] using congrArg Bits.c o.finish
  change frame (seed s w) 1024 (-1)≠seed s w (-1)
  simp [f]

theorem first_tap : (start s w).tap 0= -1 :=
  Rightmost.unique ((start s w).edge 0) (lead s w).edge

variable {x : Row} {j : Int}

theorem Track.double (h : Track x j .lead 1024) :
    let v := cells x j
    cells (frame x 2048) j=⟨v.c,v.b,v.a,v.z ^^ (v.b ^^ v.a)⟩ := by
  rw [show (2048:Nat)=1024+1024 by rfl,add]
  have a := h.gate.finish
  have b := h.returned.1.gate.finish
  simp only [Mode.finish] at a b
  rw [b,a]
  dsimp only
  cases cells x j with
  | mk c k l z => cases c <;> cases k <;> cases l <;> cases z <;> rfl

theorem Track.locate (h : Track x j .lead 1024) {k : Int} (e : Edge x k 2048) :
    k≤j-3 ∧ (k=j-3 ↔ x (j-1)≠x (j-2)) := by
  have y : Fixed x (j-3) 2048 := by
    intro i hi
    by_cases gt : i>j
    · exact h.edge.fixed.repeat 2 _ gt
    rcases (show i=j ∨ i=j-1 ∨ i=j-2 by omega) with v|v|v
    · rw [v];simpa only [cells] using congrArg Bits.c h.double
    · rw [v];simpa only [cells] using congrArg Bits.b h.double
    rw [v];simpa only [cells] using congrArg Bits.a h.double
  have a : k≤j-3 := by
    by_cases b : k>j-3
    · exact False.elim (e.1 (y _ b))
    omega
  have v : frame x 2048 (j-3)= (x (j-3) ^^ (x (j-1) ^^ x (j-2))) :=
    by simpa only [cells] using congrArg Bits.z h.double
  refine ⟨a,?_⟩
  constructor
  · intro eq b
    rw [eq] at e
    exact e.1 (by rw [v,b,Bool.xor_self,Bool.xor_false])
  intro b
  by_cases l : k<j-3
  · have r := e.2 _ l
    rw [v] at r
    exact False.elim (b ((show ∀ b a z : Bool,(z ^^ (b ^^ a))=z → b=a by decide) _ _ _ r))
  omega

theorem next_tap :
    (start s w).tap 1≤ -4 ∧ ((start s w).tap 1= -4 ↔ s.b≠s.a) := by
  have a := (lead s w).locate ((start s w).edge 1)
  have p : cells (start s w).row (-1)=s := seed_bits s w
  rw [←congrArg Bits.b p,←congrArg Bits.a p]
  exact a

/-- The intervening write is also a literal equality test.
Its answer locates a carry in every set of four leading calls. -/
theorem address (n : Nat) :
    let x := (start s w).row
    let y := frame x (1024*n+68)
    (start s w).tap 1= -4 ↔ y (-2)=y (-3) := by
  let x := (start s w).row
  let z := frame x (1024*n)
  have t : Track z (-1) .lead 1024 := (lead s w).always n
  have e : Edge z ((start s w).tap 1) 2048 := ((start s w).edge 1).shift _
  have v : cells (frame z 68) (-1)=(cells z (-1)).write := t.gate.write
  change _ ↔ frame x (1024*n+68) (-1-1)=frame x (1024*n+68) (-1-2)
  rw [add]
  have a := congrArg Bits.a v
  have b := congrArg Bits.b v
  simp only [cells,Bits.write] at a b
  change _ ↔ frame z 68 (-1-1)=frame z 68 (-1-2)
  rw [a,b]
  refine (t.locate e).2.trans ?_
  cases z (-1) <;> cases z (-1-1) <;> cases z (-1-2) <;> decide

end Rule30.Quad.Wave
