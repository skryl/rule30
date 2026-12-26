import Rule30.SuccinctWestCubeCounterSpan

/-! A second target receives a product of the two register commands.
All three inputs are literals. Each of the eight assignments has a
distinct packed lane. The remaining lanes start blank on the block. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Product
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 34000000
set_option maxRecDepth 20000
attribute [local irreducible] Rule30.run

def seed (up q c : Bool) : Nat :=
  0x195f5b804 ^^^ c.toNat ^^^ (0x700*up.toNat) ^^^ (0x1000*q.toNat)

def index (up q c : Bool) := 4*up.toNat+2*q.toNat+c.toNat

def landed (up q c : Bool) : Nat :=
  match up,q,c with
  | false, false, false => 0x19803c7b5
  | false, false, true => 0x19803c7b4
  | false, true, false => 0x19803db2e
  | false, true, true => 0x19803db2f
  | true, false, false => 0x19803c136
  | true, false, true => 0x19803c137
  | true, true, false => 0x19803ddb5
  | true, true, true => 0x19803ddb4

def initial : Nat := 0xffffffffffffffffffffffffffffffffffffff00000000000000000000000000ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff000000000000000000000000000000ffffffff00000000ffffffff00000000ffff00000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000ffffffffff0000ff0000000000ffff00ffffff000000000000000000000000000000ff00ff000000ff000000ffffff000000ff00000000000000000000000000ffff00ffffffff00ff00ffffff00ffff0000ff000000000000000000000000000000ff0000ff0000ff0000ff000000ff0000000000000000000000000000000000ffff0000ff00ff00ffffffff0000ff00ffff00000000000000000000000000ff00000000ff0000ff00ff000000ff00ff00000000000000000000000000000000ffff00ff0000ff0000ffff00ff0000ff00ff00000000000000000000000000ffffffff00ff00ffffff000000ff0000ff00ff00000000000000000000000000ffff00ff00ffffffff0000ffffff00ff0000000000000000000000000000000000ffffff0000ff00ff000000ffffff00ff00ff00000000000000000000000000cccccc3333cc33cccc33cccccc3333cc33cc3300000000000000000000000000cccc33cc33ff33cc333333ff33ff000033ffff000000000000000000000000003c0f0f3cf0f0f0f03c0f3cf0c33c0fc3c33cf000000000000000000000000000300cf00cff3000fc3cf0f0ccf3ff3303f330f0000000000000000000000000000000f330cf3c03f3c0f03cf0cc3fc0300fcff0000000000000000000000000000ccc3003fcc3f03ffc03f3c03fc3ff003c300000000000000000000000000000f0ccc3f0ff3f33f30f000ff0f3f3c0c330fc0000000000000000000000000000fc3f03cf3c0333c33c0cf3cf0f00f00c033c000000000000000000000000000003cf3cfff03cc0ff303c3ccccf3f003c30c00000000000000000000000000000cfcfcffc3c3f03c0ff03cc00f33ff3f3f0c00000000000000000000000000000333fcf0c30300f3ff3f30300cccffcc0cc33ff000000000000000000000000003cf30c3f0c0fc00033cf3cfcf33c000cc03f0000000000000000000000000000699a69a59a69599a6655555a6aa566a666aaaa

def final : Nat := 0xffffffffffffffffffffffffffffffffffffff00000000000000000000000000ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffff00ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffff0000ffffffff00000000ffffffff00000000ff0000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000ffffffffff0000ff0000000000ffff00ffffffffffffffffffffffffffffff000000ff00ff000000ff000000ffffff000000ffffffffffffffffffffffffff00ffff00ffffffff00ff00ffffff00ffff0000ffffffffffffffffffffffffff000000ff0000ff0000ff0000ff000000ff0000000000000000000000000000000000ffff0000ff00ff00ffffffff0000ff00ff00000000000000000000000000ffff00000000ff0000ff00ff000000ff00ff00ffffffffffffffffffffffffffff00ffff00ff0000ff0000ffff00ff0000ff00ffffffffffffffffffffffffffffffffffff00ff00ffffff000000ff0000ff00ffffffffffffffffffffffffffffffff00ff00ffffffff0000ffffff00ff0000ffffffffffffffffffffffffff0000ffffff0000ff00ff000000ffffff00ff0000000000000000000000000000cccccccc3333cc33cccc33cccccc3333cc33ccffffffffffffffffffffffffffcccccc33cc33ff33cc333333ff33ff000033ffffffffffffffffffffffffffffc33c0f0f3cf0f0f0f03c0f3cf0c33c0fc3c33cffffffffffffffffffffffffff0f300cf00cff3000fc3cf0f0ccf3ff3303f330ffffffffffffffffffffffffffff0000f330cf3c03f3c0f03cf0cc3fc0300fcfffffffffffffffffffffffffffc30ccc3003fcc3f03ffc03f3c03fc3ff003c30ffffffffffffffffffffffffff00f0ccc3f0ff3f33f30f000ff0f3f3c0c330fc00000000000000000000000000fffc3f03cf3c0333c33c0cf3cf0f00f00c033c00000000000000000000000000f303cf3cfff03cc0ff303c3ccccf3f003c30c0000000000000000000000000000ccfcfcffc3c3f03c0ff03cc00f33ff3f3f0c0ffffffffffffffffffffffffffff333fcf0c30300f3ff3f30300cccffcc0cc33ffffffffffffffffffffffffff3c3cf30c3f0c0fc00033cf3cfcf33c000cc03fffffffffffffffffffffffffff69699a69a59a69599a6655555a6aa566a666aa

theorem verified : rounds 35 initial 3=final := by decide +kernel

theorem columns : ∀up q c,∀i : Fin 35,
    bit 256 initial i.val (index up q c)=(seed up q c).testBit i.val ∧
    bit 256 final i.val (index up q c+144)=(landed up q c).testBit i.val := by
  decide +kernel

theorem slices : ∀i : Fin 35,
    (final >>> (256*i.val)) % 2^144=(initial >>> (256*i.val+8)) % 2^144 := by
  decide +kernel

theorem shift (i j : Nat) (l : i<35) (b : j<144) :
    bit 256 final i j=bit 256 initial i (j+8) := by
  have h := congrArg (fun x : Nat => x.testBit j) (slices ⟨i,l⟩)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,Nat.testBit_shiftRight] at h
  rw [bit,bit,show 256*i+(j+8)=256*i+8+j by omega]
  exact h

theorem bridge {x : Row} {p : Int} {j : Nat} (h : View 35 x p 0 initial j)
    (l : j<8) (n : Nat) (b : n≤18) :
    View 35 (run x (1608*n)) (p+↑(1608*n:Nat)) 0 initial (j+8*n) := by
  induction n with
  | zero => simpa [Rule30.run] using h
  | succ n ih =>
    have z := spin (ih (by omega)) (by omega) 3
    rw [verified,←run_add,show 1608*n+536*3=1608*(n+1) by omega,
      show p+↑(1608*n:Nat)+↑(536*3:Nat)=p+↑(1608*(n+1):Nat) by omega] at z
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
    Transport.View 35 25 (run x 30552) (p+30552) (landed up q c) := by
  have a : View 35 x p 0 initial (index up q c) := by
    constructor
    · intro i l
      rw [h.1 _ l]
      exact (columns up q c ⟨i,l⟩).1
    intro i
    rw [h.2,Transport.supply,pattern,pattern,show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]
  have b : ∀up q c,index up q c<8 := by decide
  have l := b up q c
  have z := spin (bridge a l 18 (by decide)) (by omega) 3
  rw [verified,←run_add,show 1608*18+536*3=30552 by decide,
    show p+↑(1608*18:Nat)+↑(536*3:Nat)=p+30552 by omega] at z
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

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Product
