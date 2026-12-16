import Rule30.CompassBellApertureSevenSoundPortRivetRepriseDelivery

/-! One common strip for the copy program. The input is a literal
bit at the first Queue tap. There is no data-dependent inverse.
The three tests below concern ordinary launches 0, 1 and 2. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

elab "repriseNat% " x:num : term => do return Lean.mkRawNatLit x.getNat

def patch : Nat := repriseNat% 0x28b32c262ff0e4750690c53c467dd041af0288a00a97a15c0cd5fd88a6f8a193fe96d56e67d9e12d91122b4576b038109be6c14904f1e33b9d02aa9e911a8dc5a9ad583b76c31c1e766351fc013f590d6bcd697e4e8a2e01ac599c3362885ed8a20ec7a564111e5247e6cd48dd92913b228712314e980a9ad138c677f135397e948ac1fcaf264741ef0c949e6630c30a8e344a018addea4dd7fc9e5f12bbf2746b825edd7e4fa40034c6a7f9aada6ae15628cd561ac8ffd8128cc8a8e0921eb1a8dd665f421588170342e879d14b2fbba9fc6bf4d7469804f9b8f9aa582dc9aa6d1115c5e889b5a739d2583f92d573b519e9c7e402a9a890e78193dc210fed180d57942e3f6ab747717e5de1f9320e0f846632cb2a300
def plate : Nat := repriseNat% 0x9fb41f95a6f04b107a5d0c7cdc45e2cb43a3761b3cb25a8994e3cfe56f7b9a381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f165a1d1bb0d9e592d44ca71e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719ca1c121cd73d931f93a8e27ed07e569bc12c41e97431f371178b2d0e8dd86cf2c96a26538f3f95bdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c79fcadef734703d2108eb4c22f9ce94bb3b07397bc4e4c4e784379fb79c67287048735cf64c7e4ea38

def wall (n : Nat) := Pin.base 882 n
def low (n : Nat) := wall n-915
def root (n : Nat) := low n+2199
def sky (n : Nat) : Row := fun i=>patch.testBit (i-low n).toNat
@[irreducible] def seed (n : Nat) := Latch.fit (sky n) 916 (wall n) (lay (wall n) 8 0)
def board (n : Nat) (b : Bool) := if b then seed n else Sentry.flip (seed n) (root n+20)
def raw (b : Bool) := if b then 0x5166584 else 0x5066584

variable (n : Nat)

theorem landed : Lower (run (seed n) 916) (wall n) 8 := by
  intro i
  unfold seed
  have a := congrFun (Latch.fitted (sky n) 916 (wall n) (lay (wall n) 8 0)).1 (wall n-↑i)
  exact a.trans ((if_pos (show wall n-↑i≤wall n by omega)).trans (lower (wall n) 8 0 i))

theorem surface : Top (seed n) (low n) patch := by
  intro i
  have h := (Latch.fitted (sky n) 916 (wall n) (lay (wall n) 8 0)).2
    0 (by decide) (low n+↑i) (by unfold low;omega)
  rw [run,run] at h
  rw [seed,h,sky,show (low n+↑i-low n).toNat=i by omega]

theorem direct : board n false=Sentry.flip (board n true) (root n+20) := rfl

theorem exposed (b : Bool) : Top (board n b) (root n) (raw b) := by
  have h : Top (seed n) (root n) (raw true) := by
    have a := (surface n).higher 2199
    rw [show patch >>> 2199=raw true by decide +kernel] at a
    exact a
  cases b
  · have g := Fork.switch h 20
    rw [show raw true ^^^ 2^20=raw false by decide +kernel] at g
    exact g
  exact h

theorem atStart : Lower (seed n) (533*↑(n+1:Nat)) 8 := by
  have a := Latch.west (landed n)
  rwa [show wall n-41*↑(916:Nat)=533*↑(n+1:Nat) by
    unfold wall Pin.base Pin.hops Pin.epoch;omega] at a

theorem fixed (b : Bool) (i : Int) (g : i<root n) : board n b i=seed n i := by
  cases b
  · rw [board,if_neg (by decide),Sentry.flip,Tower.trial,if_neg (by omega)]
  rfl

theorem finite (b : Bool) :
    Lower (board n b) (533*↑(n+1:Nat)) 8 ∧ ∀i>root n+26,board n b i=false := by
  constructor
  · intro i
    rw [fixed n b _ (by unfold root low wall Pin.base Pin.hops Pin.epoch;omega),atStart]
  intro i h
  obtain ⟨m,e⟩ : ∃m : Nat,i=root n+↑m := ⟨(i-root n).toNat,by omega⟩
  subst i
  rw [exposed]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show raw b<2^27 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
