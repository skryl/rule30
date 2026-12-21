import Rule30.BobbinLogicTailPrimeEpochForkSource

/-!
A finite program for the phase of the selected digit. It can impose
any of the four unary Boolean functions of the selector, regardless
of **all** cells east of the selector. In particular it can write
an independent operand, a complement, or a constant.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Transit.West (shift shift_ray)

def table : Bool → Bool → Nat
  | false, false => 0x2d7c751c67f2bee053d3a6a67016356c522162ee2f483070cb2f085434f46
  | true,  false => 0x2f1eb8f54b824ee7596d5889cc2e14bf692cc7f94da3f0392af1cae2d4f46
  | false, true  => 0x2d7c94469970d574f36d2a3c6305161cffde0a3344f6b2770db9b38c34f46
  | true,  true  => 0x2f39ab68473e364064bae14bd40862843871f9ff097cb5d9b3d09fd434f46

def load (a b c : Bool) := table a b ||| (c.toNat <<< 245)
def packed (w : Nat) := 0xcae2d4f46cae2d4f46cae2d4f46cae2d4f46cae2d4f46 ||| (w <<< 180)
def Program (x : Row) (a b c : Bool) := Holds (shift x (-180)) 246 (load a b c)

private theorem pulse : ∀a b c : Bool,
    Covers (motion (exactBand 246 (load a b c)) 138) 302 (packed (state c (pick c a b))) := by
  unfold Covers
  decide +kernel

private theorem reversed : ∀c d : Bool,
    (∀j : Fin 180,(packed (state c d)).testBit j.val=stock (↑j.val-180)) ∧
    (∀j : Fin 122,(packed (state c d)).testBit (j.val+180)=(state c d).testBit j.val) := by
  decide +kernel

variable {x : Row} {a b c d : Bool}

theorem unpack (h : Holds (shift x (-180)) 302 (packed (state c d))) :
    Holds x 122 (state c d) := by
  constructor
  · intro i l
    by_cases u : i+180<0
    · have e := h.west (i+180) (by omega)
      rw [shift,show i+180+-180=i by omega] at e
      exact e.trans (by unfold stock wind;rw [show (i+180)%36=i%36 by omega])
    have e := h.known (i+180).toNat (by omega)
    have f := (reversed c d).1 ⟨(i+180).toNat,by omega⟩
    dsimp only at f
    rw [shift,f,show (↑(i+180).toNat:Int)-180=i by omega,
      show (↑(i+180).toNat:Int)+-180=i by omega] at e
    exact e
  intro i l
  have e := h.known (i+180) (by omega)
  rw [shift,show (↑(i+180:Nat):Int)+-180=↑i by omega] at e
  exact e.trans ((reversed c d).2 ⟨i,l⟩)

theorem Program.install (h : Program x a b c) :
    Holds (ray x 138) 122 (state c (pick c a b)) := by
  apply unpack
  rw [←shift_ray]
  exact Holds.later h (by decide) (pulse a b c)

theorem Program.execute (h : Program x a b c) (j : Nat) :
    reading x (138+6*j) c (value (pick c a b) j) := by
  apply report
  induction j with
  | zero => exact h.install
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Carrier.add,value]
    exact cycle ih
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
