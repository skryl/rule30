import Rule30.MovingReelMint

/-! Produce and consume a real contact. A diagnostic inversion of
that one cell changes the returning register. -/
namespace Rule30.MovingReel
open CyclicScan
open ForwardLoom.Braid
open Routing.Op (LeftEq Pins readied preserve)
open Packet (Has)

def Mint.load (m : Mint) (y : Row) := m.op.load (skirt.load y)
def Given (x y : Row) (v : Bool) (s : Register) :=
  LeftEq x (skirt.load y) ∧ Has x 0 4 (packed4 v s) ∧ s.ok=true

structure Producing (x y : Row) (m : Mint) (s : Register) : Prop where
  west : LeftEq x (m.load y)
  pins : s.placed x
  legal : m.legal s

variable {m : Mint} {x y : Row} {s : Register} {v : Bool} {n : Nat}

theorem Mint.loadSame (m : Mint) (h : Pins x n y) :
    Pins (m.load x) (37+n) (m.load y) := by
  have u := preserve m.safe (preserve skirt.safe h)
  rwa [m.op_shape.1,show skirt.width=15 by rfl,show 22+(15+n)=37+n by omega] at u

theorem Producing.word (g : Producing x y m s) :
    Given (Twin.after x 14 (-8)) y (m.control s) (m.packet s) := by
  obtain ⟨p,z⟩ := readied (y:=skirt.load y) m.safe g.west
  have a := Relay.act (k:=7) p g.pins (by rw [m.op_shape.1,m.op_shape.2];decide)
    (m.issueTest s g.legal)
  rw [Twin.turn m.op x (-8) (by rw [m.op_shape.1,m.op_shape.2];decide),
    m.op_shape.2] at z a
  exact ⟨z,a,m.packet_ok _ g.legal⟩

theorem Given.control (g : Given x y v s) : x 0=v := by
  have f : (packed4 v s).testBit 0=v := by clear g;cases s;decide +revert
  exact (g.2.1 0 (by decide)).symm.trans f

theorem Given.taken (g : Given x y v s) :
    LeftEq (Twin.after x 10 (-5)) y ∧ (readPort s (!v)).placed (Twin.after x 10 (-5)) := by
  obtain ⟨p,z⟩ := readied skirt.safe g.1
  have a := Relay.act (k:=4) p g.2.1 (by decide) (skirt.minted v s g.2.2)
  rw [Twin.turn skirt x (-5) (by decide)] at z a
  exact ⟨z,a⟩

theorem Given.reverse (g : Given x y v s) : Given (flipLow x) y (!v) s := by
  refine ⟨?_,?_,g.2.2⟩
  · intro i l;rw [flipLow,if_neg (by omega),g.1 _ l]
  intro i l
  by_cases u : i=0
  · subst i
    rw [show (packed4 (!v) s).testBit 0=(!v) by clear g;cases s;decide +revert,
      Int.natCast_zero,Int.zero_add,flipLow,if_pos rfl,g.control]
  have a : ∀j : Fin 4,j.val≠0 →
      (packed4 (!v) s).testBit j.val=(packed4 v s).testBit j.val := by clear g;cases s;decide +revert
  rw [a ⟨i,l⟩ u,flipLow,if_neg (by omega)]
  exact g.2.1 i l

theorem Producing.hit (g : Producing x y m s) : run x 14 (-8)=m.control s := g.word.control

theorem Producing.take (g : Producing x y m s) :
    LeftEq (Twin.after x 24 (-13)) y ∧ (m.take s).placed (Twin.after x 24 (-13)) := by
  have z := g.word.taken
  rw [Twin.combine] at z
  exact z

theorem Producing.invert (g : Producing x y m s) :
    let z := Twin.after (flipLow (Twin.after x 14 (-8))) 10 (-5)
    LeftEq z y ∧ (m.veto s).placed z ∧ m.veto s≠m.take s := by
  have a := g.word.reverse.taken
  rw [Bool.not_not] at a
  exact ⟨a.1,a.2,(m.necessary _ g.legal).symm⟩

end Rule30.MovingReel
