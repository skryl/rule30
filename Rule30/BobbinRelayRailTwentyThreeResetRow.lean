import Rule30.BobbinRelayRailTwentyThreeReset

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The finite patch lies on the same periodic eastern background as the
unmodified array. The parameter r fills the patch from west to east.
At r = 1281 the whole converter is installed.
-/

open Transit.Time (Repeat)
open RayPeriod (ray)

def east (k : Nat) : Int := 299*(↑k+5)
def cut (k : Nat) := east k-1281

def patch (k : Nat) (a : Data) (r : Nat) : Row := fun j =>
  if cut k≤j ∧ j<cut k+↑r then bits.testBit (east k-1-j).toNat else board 0 a j

variable {x : Row} {k r : Nat} {a : Data}

theorem original (k : Nat) (a : Data) : patch k a 0=board 0 a := by
  funext j
  rw [patch,if_neg (by omega)]

theorem outside (k : Nat) (a : Data) (r : Nat) (h : r≤1281) :
    ∀ j≥299*((k+5:Nat):Int),patch k a r j=board 0 a j := by
  intro j u
  rw [patch,if_neg (by unfold cut east;omega)]

theorem common (k : Nat) (a : Data) (r : Nat) :
    ∀ j<cut k,patch k a r j=board 0 a j := by
  intro j h;rw [patch,if_neg (by omega)]

theorem adjacent (k : Nat) (a : Data) (r : Nat) (j : Int) (l : j≠cut k+↑r) :
    patch k a (r+1) j=patch k a r j := by
  rw [patch,patch];split <;> split <;> first |rfl|omega

theorem wired (k : Nat) (a : Data) : Block (patch k a 1281) (299*↑(k+5:Nat)) 1281 bits := by
  intro j l
  rw [western,patch,if_pos (by unfold cut east;omega),
    show (east k-1-(299*↑(k+5:Nat)-1-↑j)).toNat=j by unfold east;omega]

theorem boundary (k : Nat) (a : Data) (t : Nat) :
    frame (patch k a 1281) t (cut k)=decide (t%2=0) ∧
    frame (patch k a 1281) t (cut k+1)=decide (t%2=1) := by
  simpa only [cut,east,Int.natCast_add,show ((5:Nat):Int)=5 by rfl] using
    pair (outside k a 1281 (by decide)) (wired k a) t

theorem spread (p : Int) (h : ∀t, frame x t p=decide (t%2=0) ∧
    frame x t (p+1)=decide (t%2=1)) (n : Nat) :
    ∀z : Int,p-↑n≤z → z≤p+1 → Repeat (ray x z) (2^(n+1)) := by
  induction n with
  | zero =>
    intro z l u t
    rcases show z=p ∨ z=p+1 by omega with v|v
    · simp only [v,ray,(h _).1,show t+2^(0+1)=t+2 by rfl,
        show (t+2)%2=t%2 by omega]
    simp only [v,ray,(h _).2,show t+2^(0+1)=t+2 by rfl,
      show (t+2)%2=t%2 by omega]
  | succ n ih =>
    intro z l u
    by_cases q : p-↑n≤z
    · intro t
      rw [Nat.pow_succ _ (n+1),Nat.mul_two,←Nat.add_assoc,ih z q u,ih z q u]
    have v := ((ih (z+1) (by omega) (by omega)).or (ih (z+2) (by omega) (by omega))).cap
    rw [←RayPeriod.update] at v
    exact v.up.period (by rw [Nat.pow_succ _ (n+1)]; have := Nat.two_pow_pos (n+1);omega)

theorem dyadic (k : Nat) (a : Data) (n : Nat) :
    ∀p : Int, cut k-↑n≤p → p≤cut k+1 →
      Repeat (ray (patch k a 1281) p) (2^(n+1)) :=
  spread _ (boundary k a) n

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
