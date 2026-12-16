import Rule30.CopperGuardReelStop

/-! Only ten guaranteed bits beyond the first head are required.
On a second miss, eight bits remain in one of two states. Either
state forces a third high, without restrictions farther east. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

namespace Stop

open Packet (agree)
variable {x : Row} {A : Int} {a : Bool} {n m t v : Nat}

def output (v n q t : Nat) := evolve (join 1 n v q) t

theorem extend (h : Has x A n v) (k : Nat) (d : m+2*t≤n+k) :
    ∃q : Fin (2^k),Has (run x t) (A+↑t) m (output v n q.val t) := by
  let i := A+↑n
  have p : Has x i k (word x i k) := fun _ u => word_bit x i u
  exact ⟨⟨_,short x i k⟩,(h.append p).after t d⟩

theorem extract (h : Has x A n v) (l : m≤n) : word x A m=v%2^m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases u : i<m
  · rw [decide_eq_true u,Bool.true_and,word_bit _ _ u,h _ (by omega)]
  rw [decide_eq_false u,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def packet (a : Bool) := guide+(a.toNat <<< 27)
def firstCode (a : Bool) := if a then 838 else 230
def nextCode (z : Bool) := if z then 166 else 102
def withHead (v : Nat) := join 1 18 0x45a4 v

theorem Gate.seed (g : Gate x A a true) : Has x (A-13) 28 (packet a) := by
  have y : ∀a : Bool,∀i : Fin 28,(packet a).testBit i.val=
    if i.val<25 then guide.testBit i.val else if i.val=27 then a else false :=
    by decide +kernel
  have s := g.2.1
  simp only [Bool.not_true,Bool.or_eq_false_iff] at s
  intro i l
  rw [y a ⟨i,l⟩]
  dsimp only
  split
  · rw [g.1 _ (by omega),stock _ _ (by omega),
      show (A-13+↑i-(A-13)).toNat=i by omega]
  split
  · rw [show A-13+↑i=A+14 by omega,g.2.2 rfl]
  by_cases u : i=25
  · rw [show A-13+↑i=A+14-2 by omega,s.1]
  rw [show A-13+↑i=A+14-1 by omega,s.2]

theorem Gate.code (g : Gate x A a true) : Has (run x 13) A 10 (firstCode a) := by
  have w : ∀a : Bool,∀q : Fin 256,
      agree 10 (output (packet a) 28 q.val 13) (firstCode a)=true := by decide +kernel
  obtain ⟨q,d⟩ := extend (t:=13) (m:=10) g.seed 8 (by decide)
  rw [show A-13+↑(13:Nat)=A by omega] at d
  exact d.replace (by decide) (w a q)

theorem headedBits (g : Head x A) (h : Has x A n v) :
    Has x (A-18) (18+n) (withHead v) := by
  apply (lead g).append (m:=n) (b:=v)
  rw [show A-18+↑(18:Nat)=A by omega]
  exact h

theorem secondWord (g : Gate x A a true) :
    word (run (run x 13) 11) (A-7) 8=8+128*(!a).toNat := by
  have w : ∀a : Bool,∀q : Fin 4,
      output (withHead (firstCode a)) 28 q.val 11 % 256=8+128*(!a).toNat :=
    by decide +kernel
  obtain ⟨q,d⟩ := extend (t:=11) (m:=8) (headedBits g.head g.code) 2 (by decide)
  rw [show A-18+↑(11:Nat)=A-7 by omega] at d
  exact (extract d (Nat.le_refl _)).trans (w a q)

theorem secondHead (g : Gate x A a true) :
    Head (run (run x 13) 11) A ∧ run (run x 13) 11 A=(!a) := by
  have y := crop (run (run x 13) 11) (A-7) 7
  have r := word_bit (run (run x 13) 11) (A-7) (show 7<8 by decide)
  rw [secondWord g] at y r
  rw [show A-7+↑(7:Nat)=A by omega] at r
  refine ⟨⟨(rejectHead g.head g.read).1,?_⟩,?_⟩
  · cases a <;> exact y.symm
  cases a <;> exact r.symm

end Stop

end Rule30.Copper.GuardReel
