import Rule30.BobbinRelayRailTwentyThreeStrikeTrace
import Rule30.BobbinRelayRailTwentyThreeStrikeRepeat

/-! Any chosen finite prefix and the entire eastern exterior can return to an arbitrary earlier phase while a sufficiently distant operand shows any prescribed triple of changes. The prefix agrees on its entire subsequent history. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {i j t n u : Nat}

def delayTime (i j t u n : Nat) := t+clockSize i*u+clockSize j*(23-u+46*n)

theorem phaseLock (i j t n : Nat) (l : u<23) : (delayTime i j t u n-t)%46=0 := by
  rw [delayTime,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mod,Nat.mul_mod,
    Nat.mul_mod (clockSize j),clockSize,clockSize,residue24,residue24]
  omega

theorem repeatedEast (i j t n : Nat) (l : u<23) (h : i≤j) (a : Data) :
    again 0 a i (delayTime i j t u n) t := by
  intro v z b
  by_cases e : Reset.cut 0≤z
  · have d := phaseLock i j t n l
    have p : t≤delayTime i j t u n := by unfold delayTime;omega
    have f : delayTime i j t u n+v=t+v+46*((delayTime i j t u n-t)/46) := by omega
    rw [f,eastEcho _ _ _ _ _ e]
  rw [delayTime,show t+clockSize i*u+clockSize j*(23-u+46*n)+v=
    t+v+clockSize i*u+clockSize j*(23-u+46*n) by omega]
  unfold clockSize
  rw [returns _ _ j _ _ z (by unfold pin at *;omega) (by omega),
    returns _ _ i _ _ z b (by omega)]

theorem free (i t : Nat) (e : t+2*clockSize i+2≤j) (p q r : Bool) (a : Data) :
    let v := t+clockSize i*seek t p q r
    triple a j v p q r ∧ matchAt a v j := by
  have w := Nat.mul_le_mul_left (clockSize i) (show seek t p q r≤22 by unfold seek;omega)
  have v : t+clockSize i*seek t p q r+2≤19*j := by omega
  obtain ⟨_,f,g,b⟩ := align i t p q r
  refine ⟨?_,still a v⟩
  rw [triple,ready _ (by omega),ready _ (by omega),ready _ (by omega)]
  unfold clockSize
  rw [f,g,b]
  exact ⟨rfl,rfl,rfl⟩

theorem extend (i j t : Nat) (h : i≤j) (e : t+2*clockSize i+2≤j) (p q r : Bool) :
    ∀n,∃s,t<s ∧ n≤s ∧ ∀a : Data,
      again 0 a i s t ∧ triple a j s p q r ∧ matchAt a s j := by
  intro n
  let u := seek t p q r
  have v : u<23 := Nat.mod_lt _ (by decide)
  let m := 23-u+46*n
  have g := Nat.mul_le_mul_right m (show 1≤clockSize j from Nat.two_pow_pos _)
  have b : t+n<delayTime i j t u n := by unfold delayTime;unfold m at g;omega
  refine ⟨delayTime i j t u n,by omega,by omega,fun a => ?_⟩
  obtain ⟨f,c⟩ := free i t e p q r a
  exact ⟨repeatedEast _ _ _ _ v h a,f.again (Nat.le_refl _) m,c.later (Nat.le_refl _) m⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
