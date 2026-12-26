import Rule30.SuccinctWestCubeCounterProduct

/-! Clearing site two on the product board produces five copies
of the command product at a later phase.
All three inputs are literals. Each of the eight assignments has a
distinct packed lane. The remaining lanes start blank on the block. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 34000000
set_option maxRecDepth 20000
attribute [local irreducible] Rule30.run

def seed (up q c : Bool) : Nat :=
  0x195f5b800 ^^^ c.toNat ^^^ (0x700*up.toNat) ^^^ (0x1000*q.toNat)

def index (up q c : Bool) := 4*up.toNat+2*q.toNat+c.toNat

def landed (up q c : Bool) : Nat :=
  match up,q,c with
  | false, false, false => 0x1981b98f9
  | false, false, true => 0x1981b98f8
  | false, true, false => 0x1981b8c90
  | false, true, true => 0x1981b8c91
  | true, false, false => 0x1981b9cab
  | true, false, true => 0x1981b9caa
  | true, true, false => 0x1981b88de
  | true, true, true => 0x1981b88df

def initial : Nat := 0xffffffffffffffffffffffffff00000000000000000000000000000000000000ffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffff0000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff0000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000000000000000000000000000000000000000000000ffffffff00000000ffffff00000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000000000ffff0000000000ff0000ffffff00000000000000000000000000000000000000ffffff000000ff000000ff00ff00000000000000000000000000000000000000000000ff0000000000ff00ffff00000000000000000000000000000000000000000000ffff00ff0000ff000000000000000000000000000000000000000000000000000000ff000000ff00ffff00000000000000000000000000000000000000ff00000000000000ffff0000000000000000000000000000000000000000000000ff0000ff00ff00ff00ffffff0000000000000000000000000000000000000000ffff00ff00ffffffffffffff00000000000000000000000000000000000000ffff00ff00ffff00ffffff000000000000000000000000000000000000000000ff00ff0000000000ff0000ffff0000000000000000000000000000000000000033cc3333cc33cc33cccc33cc330000000000000000000000000000000000000000ff33cc00ccccccffffff33ff00000000000000000000000000000000000000c3f0f0c3c3f03cf0f0f00f3cf000000000000000000000000000000000000000cffcfc303c30fc333f303cfcf0000000000000000000000000000000000000000333f30c03f3cc0c0f3c00c3f000000000000000000000000000000000000000cf00f0f0f0c33f0f00c30c330000000000000000000000000000000000000000fc000f3cc303c3fc3c3fcc300000000000000000000000000000000000000000ff3c0cc3cccfc3c0030300c3000000000000000000000000000000000000000030cff0f0fcc3003cfc3c03c000000000000000000000000000000000000000000ff3f033c3ccff00fc3f3c300000000000000000000000000000000000000000cccfffc0c0303ccffccf00c300000000000000000000000000000000000000000003fc3f033ffc3cc33f00ff00000000000000000000000000000000000000006996aa59a5559695a9aa9965aa

def final : Nat := 0xffffffffffffffffffffffffff00000000000000000000000000000000000000ffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00000000000000000000000000000000000000000000ffff0000ffff0000ffff0000000000000000000000000000000000000000000000ffffffff00000000ffff0000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffffff00ffff0000000000ff0000ffffffffffffffffffffffffffffffffffffffffff00ffffff000000ff000000ff0000000000000000000000000000000000000000ff000000ff0000000000ff00ff00000000000000000000000000000000000000ff000000ffff00ff0000ff000000000000000000000000000000000000000000000000000000ff000000ff00ffffffffffffffffffffffffffffffffffffffffffff00000000000000ffff000000000000000000000000000000000000000000ff00ff0000ff00ff00ff00ffffffffffffffffffffffffffffffffffffffffffff00ffff00ff00ffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ff00ffff00ffffff000000000000000000000000000000000000000000ff00ff0000000000ff0000ffffffffffffffffffffffffffffffffffffffff3333cc3333cc33cc33cccc33ccffffffffffffffffffffffffffffffffffffffff00ff33cc00ccccccffffff33ffffffffffffffffffffffffffffffffffffff3cc3f0f0c3c3f03cf0f0f00f3c0000000000000000000000000000000000000000cffcfc303c30fc333f303cfcffffffffffffffffffffffffffffffffffffff000333f30c03f3cc0c0f3c00c300000000000000000000000000000000000000ffcf00f0f0f0c33f0f00c30c3300000000000000000000000000000000000000c3fc000f3cc303c3fc3c3fcc30ffffffffffffffffffffffffffffffffffffff33ff3c0cc3cccfc3c0030300c3ffffffffffffffffffffffffffffffffffffffcf30cff0f0fcc3003cfc3c03c0fffffffffffffffffffffffffffffffffffffff30ff3f033c3ccff00fc3f3c3000000000000000000000000000000000000000c0cccfffc0c0303ccffccf00c3fffffffffffffffffffffffffffffffffffffff00003fc3f033ffc3cc33f00ff00000000000000000000000000000000000000996996aa59a5559695a9aa9965

theorem verified : rounds 35 initial 13=final := by decide +kernel

theorem columns : ∀up q c,∀i : Fin 35,
    bit 256 initial i.val (index up q c)=(seed up q c).testBit i.val ∧
    bit 256 final i.val (index up q c+96)=(landed up q c).testBit i.val := by
  decide +kernel

theorem slices : ∀i : Fin 35,
    (final >>> (256*i.val)) % 2^96=(initial >>> (256*i.val+8)) % 2^96 := by
  decide +kernel

theorem shift (i j : Nat) (l : i<35) (b : j<96) :
    bit 256 final i j=bit 256 initial i (j+8) := by
  have h := congrArg (fun x : Nat => x.testBit j) (slices ⟨i,l⟩)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,Nat.testBit_shiftRight] at h
  rw [bit,bit,show 256*i+(j+8)=256*i+8+j by omega]
  exact h

theorem bridge {x : Row} {p : Int} {j : Nat} (h : View 35 x p 0 initial j)
    (l : j<8) (n : Nat) (b : n≤12) :
    View 35 (run x (6968*n)) (p+↑(6968*n:Nat)) 0 initial (j+8*n) := by
  induction n with
  | zero => simpa [Rule30.run] using h
  | succ n ih =>
    have z := spin (ih (by omega)) (by omega) 13
    rw [verified,←run_add,show 6968*n+536*13=6968*(n+1) by omega,
      show p+↑(6968*n:Nat)+↑(536*13:Nat)=p+↑(6968*(n+1):Nat) by omega] at z
    rw [show j+8*(n+1)=j+8*n+8 by omega]
    exact ⟨fun i u => (shift i _ u (by omega)).symm.trans (z.1 _ u),z.2⟩

def Ready (x : Row) (p : Int) (up q c : Bool) := Transport.View 35 25 x p (seed up q c)

variable {x : Row} {p : Int} {up q c : Bool}

theorem packet (h : Ready x p up q c) : Register x (p+12) up q 0 := by
  have a : ∀up q c,
      (∀i : Fin 6,(seed up q c).testBit (11-i.val)=(pack (select up) 0).val.testBit i.val) ∧
      (∀i : Fin 23,(seed up q c).testBit (12+i.val)=(Four.edge false true false q).testBit i.val) :=
    by decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [show p+12-1-↑i=p+↑(11-i:Nat) by omega,h.1 _ (by omega)]
    exact (a up q c).1 ⟨i,l⟩
  · intro i l
    rw [show p+12+↑i=p+↑(12+i:Nat) by omega,h.1 _ (by omega)]
    exact (a up q c).2 ⟨i,l⟩
  intro i
  rw [show p+12+↑(23:Nat)+↑i=p+↑(35:Nat)+↑i by omega,h.2]

theorem move (h : Ready x p up q c) :
    Transport.View 35 25 (run x 90584) (p+90584) (landed up q c) := by
  have a : View 35 x p 0 initial (index up q c) := by
    constructor
    · intro i l
      rw [h.1 _ l]
      exact (columns up q c ⟨i,l⟩).1
    intro i
    rw [h.2,Transport.supply,pattern,pattern,show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]
  have b : ∀up q c,index up q c<8 := by decide
  have l := b up q c
  have z := spin (bridge a l 12 (by decide)) (by omega) 13
  rw [verified,←run_add,show 6968*12+536*13=90584 by decide,
    show p+↑(6968*12:Nat)+↑(536*13:Nat)=p+90584 by omega] at z
  refine ⟨fun i l => (z.1 _ l).symm.trans (columns up q c ⟨i,l⟩).2,fun i => ?_⟩
  rw [z.2,Transport.supply,pattern,pattern,
    show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem cruise (h : Ready x p up q c) (k : Nat) :
    Ready (run x (140509184*k)) (p+↑(140509184*k:Nat)) up q c := by
  have a : ComesBack x p (140509184*k) := by
    have z := ((covers (packet h)).west 6).times k
    rw [show p+12-6-↑(6:Nat)=p by omega] at z
    exact z
  constructor
  · intro i l
    rw [show p+↑(140509184*k:Nat)+↑i=p+↑i+↑(140509184*k:Nat) by omega]
    exact (a _ (by omega)).trans (h.1 i l)
  intro i
  rw [show p+↑(140509184*k:Nat)+↑(35:Nat)+↑i=p+↑(35:Nat)+↑i+↑(140509184*k:Nat) by omega]
  exact (a _ (by omega)).trans (h.2 i)

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
