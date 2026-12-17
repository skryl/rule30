import Rule30.BobbinStationFlight
import Rule30.Quad.CommandPairLoad
import Rule30.HiddenTileRestartGrowth

/-!
The 23 initial instructions through the joint NAND, followed by erase.
The finite instruction word has an alternating western background.
This isolates the decision even after the finite controller is spent.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Compact (Suffix)
open HiddenTile.Restart (Past Bar)
open Packet (Has agree)
open Flight (Blank)
open Fresh (assign)
open Remote (fill)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6600

/-- A finite instruction word generated independently of both inputs.
The replay checks the relevant cells directly under the local rule. -/
def west : Nat :=
  0x5ecf6346e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2a158abb12a5c71284271d0fa1331b916a6ef14c85aea1013162318690187d9114e980b1e8b2064e8c38aff005d860a9f75713ab38784a78d2cfe3ccfd4ac40cebaece9ed8673712f1b13e14db894037cba12ff789f3f10e78a995dd39436fd920e70a05efe8f7f862918ac2bb656e444f639795567c3d98d0d796125b97a3c9c3342ad1f3046580e1c188eeb7fd388e94e54b5bc0512f727e584762c85d53a176e54c90fe35ae5947a369919c6c9cdb5ce5e962852b1a75033aab142e53c0980e8a5c3b24d48a93ee64e0c7f22fa0bca80195fdf13396c6344f5a685fa85f2d7460b986bc8f7acfcc9765bf1f9287ef689e056656a92a110dd4feb40577861be165f1fc5505670e32aa75f82281a96bb72b1d8bc38865f11ad589832f00b97ec96943472ba8f64135a02a2a224a2d40e555aa05d3ce7f369776f7790592bbc058ddc4c5b12f61dd103c8ca8f1f42f791fe889c12f5481435be3613bb2e90074c949ce564101f6cc4bdd1d9a9b857f9200da1ea68735f2fd08ec2aaa20a093c2a9d4eebc0e1f79950375fa30059575a0a4bea45d1f3ebc347ed9c5cdfee5c3082c8a5b3856988b79546299c01c794273d66425bc055f9b370226a62b9d70beedb360d2e01dd62f14944ffe471597345625f9e32cc10232de279863ec7e37df734e578b25910cac4ca7c13dd4459928320798f0cd4036ecae901b8695d657a12182e99a51a9122fc53a9744ba9734adb4d0add02941a9c952882abfecca229ba3e24baebfe9d3da017a4a6f12f9813aad4c97280795caa86dd07b94b3dd9395be45c6ac655fc96c876e3eb09c6d177f711b5dfd52f228bbf9ac626c1cec304b2b10cbfbf353f3010c44944f73a55aa8cb0983a17b99401ee5ea0eccd677001b5130b3c3eb3aed73dca76a68f98d3d5258a6fee7436516171d3b191b3a8882ac5a0267a2e11714352d43a697d539f8b93c899e2f88d2a303a0c4baf28111c441bc062b9a9b1d2aea1878cf77a9ee4a0948d75633607a1584f64f4411e8f1646239f0bc6524141a70105fc5ed45877b997d659866ef34ce4c6465301c11eb2a3624a2fbd8cc6d16d43f6a06111e74fb5

def base := 1 ||| (west <<< 1) ||| (38548446007904456 <<< 6535)
def word (p q : Bool) := fill (fill base 6535 p) 6536 q
def row (p q : Bool) : Row := fun i =>
  if i< -6528 then decide (i%2=0) else (word p q).testBit (i+6528).toNat

def Band (x : Row) (b : Int) := ∀ i, i≤b → x i=decide (i%2=0)
def Packed (x : Row) (a : Nat) := Band x (-6528) ∧ Suffix x (-6528) a

variable (p q : Bool)
variable {x : Row} {a b : Nat} {j : Int}

theorem entry : Packed (row p q) (word p q) := by
  constructor
  · intro i hi
    by_cases eq : i= -6528
    · subst i
      rw [row,if_neg (by decide),word,Remote.filled,Remote.filled]
      simp
      decide +kernel
    rw [row,if_pos (by omega)]
  intro i
  rw [row,if_neg (by omega),show ((-6528:Int)+↑i+6528).toNat=i by omega]

theorem past : Past (row p q) (-6528) := fun _ hi => (entry p q).1 _ (by omega)

theorem blank : Blank (row p q) 62 := by
  have e : base<2^6591 := by decide +kernel
  intro i hi
  rw [row,if_neg (by omega),word,Remote.filled,Remote.filled,if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem start :
    row p q 7=p ∧ row p q 8=q ∧
    ∀ r s i, i≠7 → i≠8 → row p q i=row r s i := by
  refine ⟨?_,?_,?_⟩
  · rw [row,if_neg (by decide),word,Remote.filled,Remote.filled,if_neg (by decide),
      if_pos (by decide)]
  · rw [row,if_neg (by decide),word,Remote.filled,if_pos (by decide)]
  intro r s i l u
  simp only [row,word,Remote.filled,show (i+6528).toNat≠6535 by omega,
    show (i+6528).toNat≠6536 by omega,if_false]

theorem Band.persists (h : Band x j) (even : j%2=0) (t : Nat) :
    Band (run x t) j := by
  intro i hi
  have g : Bar x 0 (i-t) j := fun _ _ v => h _ v
  have e := g.move even t i (by omega) hi
  rwa [Nat.zero_add] at e

theorem Band.grow (h : Band x j) (even : j%2=0) :
    Band (run x 9) (j+2) := by
  intro i hi
  have g : Bar x 0 (i-12) j := fun _ _ v => h _ v
  exact g.grow even (by omega) _ (by omega) hi

theorem Band.advance (h : Band x j) (even : j%2=0) (k : Nat) :
    Band (run x (9*k)) (j+2*↑k) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show j+2*↑(k+1:Nat)=j+2*↑k+2 by omega]
    exact ih.grow (by omega)

theorem closed (h : Band x (-6528)) (t : Nat) (lo : 29403≤t) :
    ¬ Pair.detector.fires (run x t) := by
  intro f
  have w : Has (run x t) (-33) 40 (signal .erase false) := triggered.mp f
  have a : Band (run x 29403) 6 := h.advance (by decide) 3267
  have c := a.persists (by decide) (t-29403) (-33) (by decide)
  rw [←run_add,Nat.add_sub_of_le lo] at c
  have v : run x t (-33)=true := (w 0 (by decide)).symm
  rw [v] at c
  contradiction

def forward (a : Nat) := (a <<< 1) ^^^ (a ||| (a >>> 1))

theorem push (a : Nat) : forward a=Center.driven a false := by
  rw [forward,Center.driven,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  simp [Nat.mul_comm]

def advance (a : Nat) : Nat → Nat
  | 0 => a
  | t+1 => advance (forward a) t

theorem step (a t : Nat) : advance a (t+1)=advance (Center.driven a false) t := by
  rw [advance,push]

theorem Packed.later (h : Packed x a) (t : Nat) : Packed (run x t) (advance a t) := by
  induction t generalizing x a with
  | zero => exact h
  | succ t ih =>
    rw [step,show t+1=1+t by omega,run_add]
    apply ih
    have s : Suffix x (-6529+1) a := h.2
    have e := s.pulse
    rw [h.1 _ (by decide)] at e
    exact ⟨h.1.persists (by decide) _,e⟩

theorem Packed.change (h : Packed x a) (i : Nat) (lo : 0<i) (v : Bool) :
    Packed (assign x (-6528+↑i) v) (fill a i v) := by
  constructor
  · intro j hj
    rw [assign,if_neg (by omega),h.1 _ hj]
  intro k
  simp only [Remote.filled,h.2 k,assign,
    show ((-6528:Int)+↑k= -6528+↑i)=(k=i) by apply propext;omega]

def alert (a : Nat) := agree 40 (a >>> 6495) (signal .erase false)

theorem matchBits {n : Nat} (h : Has x j n a) (g : Has x j n b) : agree n a b=true := by
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · simp [Nat.testBit_and,hi,h i hi,g i hi]
  simp [Nat.testBit_and,hi]

theorem Packed.alarm (h : Packed x a) : Pair.detector.fires x ↔ alert a=true := by
  have s : Has x (-33) 40 (a >>> 6495) := by
    intro i _
    rw [Nat.testBit_shiftRight,h.2]
    congr 1
    omega
  rw [Pair.detector,triggered]
  exact ⟨matchBits s,fun e => s.replace (Nat.le_refl _) e⟩

end Rule30.Quad.Command.BobbinStation.Home
