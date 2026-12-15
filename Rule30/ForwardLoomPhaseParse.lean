import Rule30.ForwardLoomPhaseLane

/-! At this strobe, a complete Queue parse at any command
boundary is possible only for the unique reference input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
open Pulse (Word)
variable {c : Clock} {u w v : Word} {n j : Nat}

theorem isolated (e : c.E=launch 0 w) (r : launch 0 u+n=launch (3*j) v)
    (a : u.length≤j) (b : w.length≤j) (i : Nat) (y : Word) :
    c.parse (c.row n) (3*i) y=true ↔ w=u ∧ i=j ∧ y=v := by
  have g (h : w=u) : c.parse (c.row n) (3*i) y=true ↔ i=j ∧ y=v := by
    rw [c.parsed (show c.E+n=launch (3*j) v by rw [e,h,r])]
    exact and_congr (by omega) Iff.rfl
  constructor
  · intro p
    rw [parse,c.test,e] at p
    have k : 2^(3*i+1) ∣ 2^(precision (3*i) y) :=
      Nat.pow_dvd_pow _ (by unfold precision;omega)
    have d : (launch 0 w+n)%2^(3*i+1)=2^(3*i) := by
      rw [←Nat.mod_mod_of_dvd _ k,p,Nat.mod_mod_of_dvd _ k,digit]
    have h := (separates a b (by rw [r];exact aligned ..) d).symm
    refine ⟨h,(g h).mp ?_⟩
    rw [parse,c.test,e];exact p
  exact fun h => (g h.1).mpr h.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock

namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Duel (raw)
open Focus.Path (state)

def upper (N : Nat) := N/14-4-middle N
def reference (N : Nat) := raw (middle N) (upper N) true
def output (N : Nat) := Duel.payload (middle N) (upper N) true

variable (m n : Nat) (b : Bool)

theorem dimensions : Duel.size (middle (Duel.size m n)) (upper (Duel.size m n))=Duel.size m n := by
  dsimp [Duel.size,middle,upper]
  omega

theorem central : launch 0 (reference (Duel.size m n))+age (Duel.size m n)=
    launch (3*Duel.index m n) (output (Duel.size m n)) := by
  let N := Duel.size m n
  have h := Duel.arrival (middle N) (upper N) true
  change launch 0 (reference N)+(Duel.plan (middle N) (upper N) true).age=
    launch (Duel.address (Duel.size (middle N) (upper N))) (output N) at h
  rw [←ForwardLoom.Weights.age,show Duel.size (middle N) (upper N)=N from dimensions m n] at h
  exact h

theorem identifies : raw m n b=reference (Duel.size m n) ↔ m=middle (Duel.size m n) ∧ b=true := by
  rw [reference]
  constructor
  · intro h
    have l := congrArg Duel.leftCount h
    have d := congrArg Duel.flag h
    rw [Duel.leftValue,Duel.leftValue] at l
    rw [Duel.flagValue,Duel.flagValue] at d
    exact ⟨l,d⟩
  rintro ⟨g,rfl⟩
  have h : n=upper (Duel.size m n) := by dsimp [upper,Duel.size,middle] at *;omega
  exact (congrArg (fun i => raw i n true) g).trans (congrArg (fun j => raw _ j true) h)

theorem parse (i : Nat) (v : Bits) :
    let c := clock m n b
    c.parse (c.row (age (Duel.size m n))) (3*i) v=true ↔
      (m=middle (Duel.size m n) ∧ b=true) ∧ i=Duel.index m n ∧ v=output (Duel.size m n) := by
  dsimp only
  rw [←identifies]
  apply (clock m n b).isolated (calibrated m n b).2.1 (central m n)
  · rw [reference,Duel.length,dimensions]
    unfold Duel.index
    omega
  rw [Duel.length]
  unfold Duel.index
  omega

end Rule30.SparseTag.Tuned
