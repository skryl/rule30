import Rule30.WatchHeadCanalDiagonalTime

/-! Eighteen consecutive pairs of bits identify the phase of the
moving wall. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

set_option exponentiation.threshold 1024

def equalBits (d : Nat) := (bits ^^^ spin bits d) ^^^ (2^533-1)
def equalPairs (d : Nat) := equalBits d &&& spin (equalBits d) 532

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem distinguish : ∀ d : Fin 533, d.val≠0 → chain (equalPairs d.val) 17=0 := by
  decide +kernel

theorem pairSharp : ∀ k : Fin 17,
    bit (-40*354-40*↑k.val)=bit (-40*354+256-40*↑k.val) ∧
    bit (-40*354-40*↑k.val-1)=bit (-40*354+256-40*↑k.val-1) := by decide +kernel

theorem equalAt {i j : Int} {d : Nat} (a : d=((j-i)%533).toNat)
    (h : bit i=bit j) : (equalBits d).testBit (i%533).toNat=true := by
  rw [equalBits,Nat.testBit_xor,Nat.testBit_xor,
    spinAt (m:=bits) (i:=(i%533).toNat) (d:=d) (by decide +kernel) (by omega) (by omega),
    Nat.testBit_two_pow_sub_one,decide_eq_true (show (i%533).toNat<533 by omega),
    show ((i%533).toNat+d)%533=(j%533).toNat by omega]
  change ((bit i ^^ bit j) ^^ true)=true
  rw [h,Bool.xor_self,Bool.false_xor]


theorem identify {p q : Int} (h : ∀ k : Nat, k≤17 →
    bit (p-40*↑k)=bit (q-40*↑k) ∧ bit (p-40*↑k-1)=bit (q-40*↑k-1)) :
    p%533=q%533 := by
  let d : Fin 533 := ⟨((q-p)%533).toNat,by omega⟩
  have v : (chain (equalPairs d.val) 17).testBit (p%533).toNat=true := by
    apply scan
    intro k l
    rw [equalPairs,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨equalAt (by dsimp [d];omega) (h k l).1,spinYes (by omega) (by decide) ?_⟩
    rw [show (((p-40*↑k)%533).toNat+532)%533=((p-40*↑k-1)%533).toNat by omega]
    exact equalAt (by dsimp [d];omega) (h k l).2
  by_cases e : d.val=0
  · dsimp [d] at e
    omega
  simp [distinguish d e] at v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
