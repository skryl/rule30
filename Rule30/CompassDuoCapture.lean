import Rule30.CompassDuoFinish

/-!
The only signed passage is the second coordinate during capture.
Its physical zero interval lies entirely between the endpoints of
the first leg or inside the second leg. Both companions are strictly
positive at those ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Queue (budget data body production)
open Axle (charge denominator large small)
open ForwardTandem (item)
open ForwardSlice (device)

def fits (d B : Nat) := 3*(2850+32*(B:Int))≤denominator d

theorem fits_item (p : CTS.Program) (k : Nat) (bit : Bool) :
    fits (data p).length (body (item (device p) (Queue.phase p k).val bit)) := by
  have g := Queue.enough p (Queue.phase p k)
  have z : Queue.width p≤(data p).length := by
    rw [Queue.length]
    exact Nat.le_mul_of_pos_right _ p.positive
  have l := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=Queue.signals (p.rules (Queue.phase p k))))
    (Nat.pow_le_pow_right (by decide : 0<2)
      (show (Queue.signals (p.rules (Queue.phase p k))).log2+1≤(data p).length by omega))
  rw [ForwardTandem.instruction,production]
  unfold Queue.signals at l
  have := Axle.room (data p).length
  have h := Nat.two_pow_pos (data p).length
  unfold fits denominator
  cases bit <;> simp [body] <;> omega

variable {d B A U Q V E M : Nat} {x : Int}

theorem captureFirst (g : fits d B) (p : 0<x) (q : 0<Q)
    (m : x+ -(3*(2850+32*(B:Int)))*Q= -3*↑M) (r : denominator d≤3*↑M) :
    Path d ⟨512*↑Q,x,0⟩ Q ⟨0,-3*↑M,49*↑Q⟩ := by
  have h := range d
  refine .leg ⟨-512,-(3*(2850+32*↑B)),49⟩ ?_ ?_ ?_
  · simp only [speed]
    unfold fits at g
    omega
  · intro i j
    simp only [safe,away,shift]
    by_cases y : i=Q
    · rw [y];omega
    by_cases z : i=0
    · rw [z,Int.ofNat_zero,Int.mul_zero]; omega
    omega
  simp only [shift,Bank.mk.injEq]
  omega

theorem capture (g : fits d B) (q : budget d 1≤V) (k : Q=8*V) (m : A+B*Q=E+U)
    (l : 4*Q≤E) (r : charge A U Q<0) :
    Path d ⟨512*↑Q,-3*charge A U Q,0⟩ (32*E-92*Q) (stored (8*E) V) := by
  let M := 32*E-94*Q
  have p := Axle.positive d
  have i : 0<M := by unfold M;omega
  have z : denominator d≤3*↑M := by unfold denominator M;omega
  let s : Bank := ⟨0,-3*↑M,49*↑Q⟩
  let t : Bank := ⟨49*↑M,0,49*↑Q⟩
  have f : Path d ⟨512*↑Q,-3*charge A U Q,0⟩ Q s := by
    refine captureFirst g (by omega) (by omega) ?_ z
    have w : (B:Int)*↑Q=↑(B*Q) := (Int.natCast_mul ..).symm
    rw [Int.neg_mul (3*(2850+32*(B:Int))),Int.mul_assoc 3 _,Int.add_mul,Int.mul_assoc 32 _,w,charge]
    unfold M
    omega
  have h : Path d s M t := by
    refine .leg ⟨49,3,0⟩ (by apply normal <;> decide) ?_ ?_
    · intro j y
      simp only [safe,away,shift,s]
      omega
    simp only [s,t,shift,Bank.mk.injEq]
    omega
  have j : Path d t Q (stored (8*E) V) := by
    refine .leg ⟨4606,49,-49⟩ (by apply normal <;> decide) ?_ ?_
    · intro j y
      simp only [safe,away,shift,t]
      omega
    simp only [t,shift,Bank.mk.injEq,stored,pair,large,small,M]
    omega
  exact (f.thenDo h).trans j (by unfold M;omega)

end Rule30.Rotor.Front.Pair.Compass.Duo
