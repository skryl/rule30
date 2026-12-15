import Rule30.ForwardLoomToggleCount
import Rule30.ForwardLoomToggleHead

/-! At a tie, sites 4 through 11 show the same pulse on the same
input across both path parities. The next cell selects the output.
The one-bit diagnostics change each answer in both directions. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Center (word_bit)
open Center.Reverse (word short)

variable {x : Row}

def selected (x : Row) := Base x 4 120 ∧ word x 4 8=0x12 ∧ x 13=true

theorem selector (h : selected x) :
    (x 12=true → first x 16) ∧ (x 12=false → ¬rings x) := by
  have a : word x 4 10%2^8=0x12 := by
    rw [Register.clip _ _ (by decide : 8≤10)]
    exact h.2.1
  have q : (word x 4 10).testBit 8=x 12 := word_bit _ _ (by decide : 8<10)
  have r : (word x 4 10).testBit 9=true := (word_bit _ _ (by decide : 9<10)).trans h.2.2
  have g := short x 4 10
  rw [Nat.testBit_to_div_mod] at q r
  rw [decide_eq_true_eq] at r
  constructor
  · intro e
    apply passed h.1
    rw [e,decide_eq_true_eq] at q
    omega
  intro e
  rw [e,decide_eq_false_iff_not] at q
  have b : word x 4 10=0x212 := by omega
  rw [←Register.clip _ _ (by decide : 10≤12)] at b
  have a := short x 4 12
  have p : Band x 4 120 12 (capture 0) := by
    refine ⟨h.1,?_⟩
    have z : word x 4 12=0x212 ∨ word x 4 12=0x612 ∨ word x 4 12=0xa12 ∨
        word x 4 12=0xe12 := by omega
    rcases z with u|u|u|u <;> rw [u] <;> decide +kernel
  rintro ⟨t,f⟩
  exact (caught p t).1.quiet (by decide) (by omega) f

theorem reverse (h : selected x) : selected (Copy.flip x 12) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [Copy.flip,if_neg (by omega),h.1 _ hi]
  · have k := h.2.1
    rw [←k]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases u : i<8
    · rw [word_bit _ _ u,word_bit _ _ u,Copy.flip,if_neg (by omega)]
    have p := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 8≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p)]
  rw [Copy.flip,if_neg (by decide),h.2.2]

def rendezvous (m j : Nat) := run (line m true j j) (due (depth m) j)

theorem carried (m j : Nat) :
    selected (rendezvous m j) ∧ rendezvous m j 12=(!mark j) := by
  have p := field (movingArmed (Memory.top m true) j) (synchronized m j j) (transitTime m j).2
  have q := (arrival m j).read
  rw [rendezvous,line,(deliver p).1]
  refine ⟨⟨(meet _).1,?_,?_⟩,?_⟩
  · rw [←Register.clip _ _ (by decide : 8≤12),(meet _).2,
      ←Register.clip _ _ (by decide : 8≤10)]
    change (2+16*(word _ (atSite 0) 10%2^8))%2^8=0x12
    split at q
    · rw [q]
    rcases q with u|u <;> rw [u] <;> decide
  · rw [join,if_neg (by decide)]
    change run (east (Memory.raw m true) j) (due (depth m) j) (atSite 0+↑(5:Nat))=true
    rw [←word_bit (run (east (Memory.raw m true) j) (due (depth m) j)) (atSite 0) (by decide : 5<10)]
    split at q
    · rw [q];decide
    rcases q with u|u <;> rw [u] <;> decide
  rw [join,if_neg (by decide)]
  exact (arrival m j).tag.1

theorem switch (m j : Nat) :
    let x := rendezvous m j
    (j%2=0 → first x 16 ∧ ¬rings (Copy.flip x 12)) ∧
    (j%2=1 → ¬rings x ∧ first (Copy.flip x 12) 16) := by
  have h := carried m j
  have a := selector h.1
  have b := selector (reverse h.1)
  have f : Copy.flip (rendezvous m j) 12 12=mark j := by
    rw [Copy.flip,if_pos rfl,h.2,Bool.not_not]
  constructor
  · intro e
    refine ⟨a.1 ?_,b.2 ?_⟩ <;> simp [f,h.2,mark,e]
  intro e
  refine ⟨a.2 ?_,b.1 ?_⟩ <;> simp [f,h.2,mark,e]

end Rule30.ForwardLoom.Toggle
