import Rule30.SuccinctWestCubeCounterTripleLink

/-! One additional independent target bit to the west. All 16
assignments are followed simultaneously through 13 sections of
6968 ticks, without any assumption on the remaining western sites. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 17000
attribute [local irreducible] Rule30.run

def seed (up q c r : Bool) := r.toNat+2*Triple.seed up q c

def index (up q c r : Bool) := 2*Triple.index up q c+r.toNat

def landed (up q c r : Bool) : Nat :=
  match up,q,c,r with
  | false, false, false, false => 0x3303731f3
  | false, false, false, true => 0x3303731f2
  | false, false, true, false => 0x3303731f0
  | false, false, true, true => 0x3303731f1
  | false, true, false, false => 0x330371920
  | false, true, false, true => 0x330371921
  | false, true, true, false => 0x330371923
  | false, true, true, true => 0x330371922
  | true, false, false, false => 0x330373956
  | true, false, false, true => 0x330373957
  | true, false, true, false => 0x330373954
  | true, false, true, true => 0x330373955
  | true, true, false, false => 0x3303711bd
  | true, true, false, true => 0x3303711bc
  | true, true, true, false => 0x3303711bf
  | true, true, true, true => 0x3303711be

def initial : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffff000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffffffff00000000000000000000ffff00000000ffffffffffff000000000000ffffffffffff000000000000ffff000000000000ffff0000ffff000000000000000000000000ffff00000000000000000000ffff0000ffffffff000000000000000000000000ffffffff0000ffff00000000ffff00000000000000000000000000000000000000000000ffff000000000000ffff0000ffffffff000000000000ffff0000000000000000000000000000ffffffff0000000000000000000000000000ffff00000000ffff0000ffff0000ffff0000ffffffffffff0000000000000000ffffffff0000ffff0000ffffffffffffffffffffffffffff000000000000ffffffff0000ffff0000ffffffff0000ffffffffffff00000000000000000000ffff0000ffff00000000000000000000ffff00000000ffffffff0000000000000f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f0f0f00f0ff0f00f0f0000000000000000ffff0f0ff0f00000f0f0f0f0f0f0ffffffffffff0f0fffff000000000000f00fff00ff00f00ff00fff000ff0ff00ff00ff0000ff0ff0ff00000000000000f0fffff0fff00f000ff00f00fff00f0f0fff0f000ff0fff0ff00000000000000000f0f0fff0f00f0000fff0ff0f000f000ff0ff00000f00fff00000000000000f0ff0000ff00ff00ff00f00f0fff00ff0000f00f00f00f0f0000000000000000fff0000000ff0ff0f00f000ff00ffff00ff00ffff0f00f000000000000000000ffff0ff000f0f00ff0f0f0fff00ff000000f000f0000f00f00000000000000000f00f0ffff00ff00fff0f00f00000ff0fff00ff0000ff000000000000000000000ffff0fff000f0ff00ff0f0ffff0000fff00fff0ff00f000000000000000000f0f0f0fffffff000f0000f000ff0f0fffff0f0ff0000f00f00000000000000000000000ffff00fff000f0ffffff00ff0f00f0fff0000ffff00000000000000003cc3c33ccccc33c3cc333333c33cc333ccc3ccccc3c33c33cccc00000000000055a699a59565999a9a5a966996699659a566696aa5566969aaaa

def final : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffff0000ffffffff00000000000000000000ffff00000000ffffffffffffffffffff0000ffffffffffff000000000000ffff000000000000ffff0000000000000000ffff000000000000ffff00000000000000000000ffff0000ffff000000000000ffff000000000000ffffffff0000ffff00000000ffff00000000000000000000000000000000000000000000ffff000000000000ffff0000ffffffffffffffffffffffff0000000000000000000000000000ffffffff00000000000000000000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffffffffffffffffffff0000ffffffff0000ffff0000ffffffffffffffffffffffffffffffffffff0000ffffffff0000ffff0000ffffffff0000ffffffffffff00000000000000000000ffff0000ffff00000000000000000000ffff00000000ffffffffffffffff0f0f0f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f0f0f00f0ff0f0ffffffffffffffff0000ffff0f0ff0f00000f0f0f0f0f0f0ffffffffffff0f0fffffffffffff0ff0f00fff00ff00f00ff00fff000ff0ff00ff00ff0000ff0ff00000000000000000f0fffff0fff00f000ff00f00fff00f0f0fff0f000ff0fff0ffffffffffff0000000f0f0fff0f00f0000fff0ff0f000f000ff0ff00000f00f000000000000fffff0ff0000ff00ff00ff00f00f0fff00ff0000f00f00f00f0f000000000000f00ffff0000000ff0ff0f00f000ff00ffff00ff00ffff0f00f00ffffffffffff0f0fffff0ff000f0f00ff0f0f0fff00ff000000f000f0000f00ffffffffffffff0ff0f00f0ffff00ff00fff0f00f00000ff0fff00ff0000ff000ffffffffffffff0f00ffff0fff000f0ff00ff0f0ffff0000fff00fff0ff00f00000000000000f000f0f0f0fffffff000f0000f000ff0f0fffff0f0ff0000f00fffffffffffffff000000000ffff00fff000f0ffffff00ff0f00f0fff0000ffff000000000000c3c33cc3c33ccccc33c3cc333333c33cc333ccc3ccccc3c33c33ffffffffffff5a6955a699a59565999a9a5a966996699659a566696aa5566969

theorem verified : rounds 36 initial 13=final := by decide +kernel

theorem columns : ∀up q c r,∀i : Fin 36,
    bit 256 initial i.val (index up q c r)=(seed up q c r).testBit i.val ∧
    bit 256 final i.val (index up q c r+192)=(landed up q c r).testBit i.val := by
  decide +kernel

theorem slices : ∀i : Fin 36,
    (final >>> (256*i.val)) % 2^192=(initial >>> (256*i.val+16)) % 2^192 := by
  decide +kernel

theorem shift (i j : Nat) (l : i<36) (b : j<192) :
    bit 256 final i j=bit 256 initial i (j+16) := by
  have h := congrArg (fun x : Nat => x.testBit j) (slices ⟨i,l⟩)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,Nat.testBit_shiftRight] at h
  rw [bit,bit,show 256*i+(j+16)=256*i+16+j by omega]
  exact h

theorem bridge {x : Row} {p : Int} {j : Nat} (h : View 36 x p 0 initial j)
    (l : j<16) (n : Nat) (b : n≤12) :
    View 36 (run x (6968*n)) (p+↑(6968*n:Nat)) 0 initial (j+16*n) := by
  induction n with
  | zero => simpa [Rule30.run] using h
  | succ n ih =>
    have z := spin (ih (by omega)) (by omega) 13
    rw [verified,←run_add,show 6968*n+536*13=6968*(n+1) by omega,
      show p+↑(6968*n:Nat)+↑(536*13:Nat)=p+↑(6968*(n+1):Nat) by omega] at z
    rw [show j+16*(n+1)=j+16*n+16 by omega]
    exact ⟨fun i u => (shift i _ u (by omega)).symm.trans (z.1 _ u),z.2⟩


def Ready (x : Row) (p : Int) (up q c r : Bool) :=
  Triple.Ready x p up q c ∧ x (p-1)=r

variable {x : Row} {p : Int} {up q c r : Bool}

theorem packet (h : Ready x p up q c r) :
    Transport.View 36 25 x (p-1) (seed up q c r) := by
  have a : ∀up q c r,(seed up q c r).testBit 0=r ∧ ∀i : Fin 35,
      (seed up q c r).testBit (i.val+1)=(Triple.seed up q c).testBit i.val := by decide +kernel
  constructor
  · intro i l
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero,h.2,(a up q c r).1]
    | succ i =>
      rw [show p-1+↑(i+1:Nat)=p+↑i by omega,h.1.1 _ (by omega)]
      exact ((a up q c r).2 ⟨i,by omega⟩).symm
  intro i
  rw [show p-1+↑(36:Nat)+↑i=p+↑(35:Nat)+↑i by omega,h.1.2]

theorem move (h : Ready x p up q c r) :
    Transport.View 36 25 (run x 90584) (p-1+90584) (landed up q c r) := by
  have a : View 36 x (p-1) 0 initial (index up q c r) := by
    constructor
    · intro i l
      rw [(packet h).1 _ l]
      exact (columns up q c r ⟨i,l⟩).1
    intro i
    rw [(packet h).2,Transport.supply,pattern,pattern,show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]
  have b : ∀up q c r,index up q c r<16 := by decide
  have l := b up q c r
  have z := spin (bridge a l 12 (by decide)) (by omega) 13
  rw [verified,←run_add,show 6968*12+536*13=90584 by decide,
    show p-1+↑(6968*12:Nat)+↑(536*13:Nat)=p-1+90584 by omega] at z
  refine ⟨fun i l => (z.1 _ l).symm.trans (columns up q c r ⟨i,l⟩).2,fun i => ?_⟩
  rw [z.2,Transport.supply,pattern,pattern,
    show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]


theorem cycle (h : Ready x (Triple.left (2*k)) up q c r) :
    Ready (run x (140509184*(2*k))) (-90957) up q c r := by
  refine ⟨Triple.arrive h.1,?_⟩
  have z := ((covers (Triple.packet h.1)).west 7).times k
  rw [show Triple.left (2*k)+12-6-↑(7:Nat)=Triple.left (2*k)-1 by omega,
    show 2195456*2^7*k=140509184*(2*k) by omega] at z
  have a := z (Triple.left (2*k)-1) (by omega)
  rw [Ruler.frame,show Triple.left (2*k)-1+↑(140509184*(2*k):Nat)= -90957-1 by
    unfold Triple.left Triple.date;omega,h.2] at a
  exact a

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
