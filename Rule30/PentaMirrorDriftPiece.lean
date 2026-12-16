import Rule30.PentaMirrorDriftRead

/-! Turning the small chunk checks into a spatial, one-tick law. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

open Center.Reverse

structure Piece where
  a : Kind
  j : Nat
  t : Nat

def Piece.valid (p : Piece) := p.j<width p.a
def Piece.bit (p : Piece) := (chunk p.t p.a).testBit p.j
def Piece.read (p : Piece) (r : Nat) := (padded p.t p.a).testBit (p.j+r)
def Piece.fits (p q : Piece) :=
  (q.a=p.a ∧ q.j=p.j+1 ∧ q.t=p.t) ∨
  (p.j+1=width p.a ∧ q.j=0 ∧ east p.t p.a=chunk q.t q.a)

def Piece.next (p : Piece) : Piece := ⟨p.a,p.j,p.t+1⟩

theorem low (a : Kind) (t j : Nat) (h : j<width a) :
    (padded t a).testBit j=(chunk t a).testBit j := by
  have e : padded t a%2^(width a)=chunk t a := by
    rw [padded,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (link _ _).1]
  have b := congrArg (fun x : Nat => x.testBit j) e
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using b

theorem high (a : Kind) (t r : Nat) :
    (padded t a).testBit (width a+r)=(east t a).testBit r := by
  rw [←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,padded,
    Nat.add_mul_div_left _ _ (by exact Nat.two_pow_pos _),
    Nat.div_eq_of_lt (link _ _).1,Nat.zero_add]

theorem Piece.follows {p q : Piece} (a : Piece.fits p q) {r : Nat} (l : r<26) :
    p.read (r+1)=q.read r := by
  rw [Piece.read,Piece.read]
  rcases a with ⟨b,c,d⟩|⟨b,c,d⟩
  · rw [b,c,d,show p.j+1+r=p.j+(r+1) by omega]
  rw [c,Nat.zero_add,show p.j+(r+1)=width p.a+r by omega,high,d,
    low _ _ _ (Nat.lt_of_lt_of_le l (big _))]

variable {F : Int → Piece} (v : ∀i,(F i).valid) (a : ∀i,(F i).fits (F (i+1)))
include v a

theorem atOffset (i : Int) (r : Nat) (b : r≤26) :
    (F i).read r=(F (i+r)).bit := by
  induction r generalizing i with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero,Piece.read,Nat.add_zero,Piece.bit]
    exact low _ _ _ (v i)
  | succ r ih =>
    rw [Piece.follows (a i) (by omega),ih _ (by omega),show i+1+r=i+↑(r+1:Nat) by omega]

theorem raw (i : Int) :
    word (fun k => (F k).bit) i 27=(padded (F i).t (F i).a >>> (F i).j)%2^27 := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases b : r<27
  · rw [Center.word_bit _ _ b,Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,
      Nat.testBit_shiftRight]
    exact (atOffset v a i r (by omega)).symm
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _)
    (Nat.pow_le_pow_right (by decide) (by omega))),Nat.testBit_mod_two_pow]
  simp [b]

theorem motion (i : Int) :
    step (fun k => (F k).bit) (i+1)=(F i).next.bit := by
  have e := congrArg (fun x : Nat => x.testBit (F i).j) (link (F i).t (F i).a).2
  dsimp only at e
  rw [Nat.testBit_mod_two_pow,decide_eq_true (show (F i).j<width (F i).a from v i),Bool.true_and,HiddenTile.tick_bit] at e
  rw [step,show i+1-1=i by omega,show i+1+1=i+↑(2:Nat) by omega,
    ←atOffset v a _ 2 (by decide),show i+1=i+↑(1:Nat) by omega,
    ←atOffset v a _ 1 (by decide)]
  have f := atOffset v a i 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at f
  rw [←f]
  exact e

end Rule30.Penta.Mirror.Drift
