import Rule30.BobbinRelayRailTwentyThreeStrikePhase

/-! A fixed increasing sequence of addresses. At each stage add at most 22 periods of the preceding region. This preserves earlier outputs and chooses all three next samples at a still undisturbed operand. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

abbrev clockSize (i : Nat) := Reset.duration 0 i

def depth : Nat → Nat
  | 0 => 2
  | n+1 => depth n+1+clockSize (depth n)

def schedule (start : Nat) (x y z : Data) : Nat → Nat
  | 0 => start
  | n+1 =>
    let t := schedule start x y z n
    t+clockSize (depth n)*seek t (x n) (y n) (z n)

variable {i j n t u : Nat} {a x y z : Data}

theorem grow (l : i<j) : 32*clockSize i≤clockSize j := by
  unfold clockSize Reset.duration ArrayBit.period
  rw [show 32=2^5 by decide,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold Reset.bound;omega)

theorem depthStep (n : Nat) : depth n<depth (n+1) := by
  rw [depth];omega

theorem depthBound (l : i≤n) : depth i≤depth n := by
  induction n with
  | zero => rw [show i=0 by omega]
  | succ n ih =>
    by_cases h : i=n+1
    · rw [h]
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (depthStep _))

theorem startBound (h : t<7993) : t<clockSize (depth 0) := by
  have p : 8192≤clockSize (depth 0) := by
    rw [show 8192=2^13 by decide]
    exact Nat.pow_le_pow_right (by decide) (show 13≤11*Reset.bound 0 (depth 0) by decide)
  omega

theorem short (h : t<clockSize (depth n)) (p q r : Bool) :
    t+clockSize (depth n)*seek t p q r<23*clockSize (depth n) := by
  have l : seek t p q r≤22 := by unfold seek;omega
  have w := Nat.mul_le_mul_left (clockSize (depth n)) l
  omega

theorem duration (h : t<7993) (x y z : Data) (n : Nat) :
    schedule t x y z n<clockSize (depth n) := by
  induction n with
  | zero => exact startBound h
  | succ n ih =>
    have w := short ih (x n) (y n) (z n)
    have v := grow (depthStep n)
    rw [schedule]
    dsimp only
    omega

theorem unspent (a : Data) (i u : Nat) (h : u≤186*i) :
    pins 0 u a i=(a i ^^ pattern u) := by
  have e := shield (t:=u) (i:=i) (same 0 a) (fun v l => early _ _ _ _ (by omega))
  exact (e 0 (by decide)).trans (phaseAt a i u)

def triple (a : Data) (i t : Nat) (p q r : Bool) :=
  pins 0 t a i=(a i ^^ p) ∧ pins 0 (t+1) a i=(a i ^^ q) ∧ pins 0 (t+2) a i=(a i ^^ r)

theorem newTriple (h : t<clockSize (depth n)) (p q r : Bool) (a : Data) :
    triple a (depth (n+1)) (t+clockSize (depth n)*seek t p q r) p q r := by
  have b := short h p q r
  have w : t+clockSize (depth n)*seek t p q r+2≤186*depth (n+1) := by
    rw [depth];omega
  obtain ⟨_,f,g,e⟩ := align (depth n) t p q r
  rw [triple,unspent _ _ _ (by omega),unspent _ _ _ (by omega),unspent _ _ _ (by omega)]
  exact ⟨congrArg (fun v => a _ ^^ v) f,congrArg (fun v => a _ ^^ v) g,
    congrArg (fun v => a _ ^^ v) e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
