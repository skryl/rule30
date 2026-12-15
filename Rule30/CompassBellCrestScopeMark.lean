import Rule30.CompassBellCrestScopeTail
import Rule30.CompassBellCrestRibbonEarly

/-!
At comparison times the lowest departure from the background
has a recognizable position and age. Its eight bits distinguish
a newly written request or cap from every later passage.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Queue.Flare
open Center.Reverse (word)

def wall : Row := fun j => bit (38+j)

def fresh (j : Int) (v : Nat) : Prop :=
  if j%143=123 then v=176 else v=120 ∨ v=122 ∨ v=126

structure Signature (x : Row) (j : Int) (initial : Prop) : Prop where
  pos : 0≤j
  grid : j%143=20 ∨ j%143=123
  low : ∀ i<j, x i=wall i
  off : word x j 8≠word wall j 8
  age : fresh j (word x j 8) ↔ initial

variable {x y : Row} {i j R : Int} {b c : Prop}

theorem sameWord {n : Nat} (e : ∀ k<n,x (j+↑k)=y (i+↑k)) :
    word x j n=word y i n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases l : k<n
  · rw [Center.word_bit _ _ l,Center.word_bit _ _ l,e k l]
  have q := Nat.pow_le_pow_right (by decide : 0<2) (show n≤k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ n) q),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ n) q)]

theorem Match.bits (m : Match x y R) (p : 0≤j) (q : j+7≤R) :
    word x j 8=word y j 8 :=
  sameWord (fun k h => m _ (by omega) (by omega))

theorem wallBits (j : Int) (g : j%143=20 ∨ j%143=123) :
    word wall j 8=(if j%143=123 then 144 else 124) := by
  rcases g with e|e
  · rw [if_neg (by omega)]
    have u : word wall j 8=word wall 20 8 := by
      apply sameWord
      intro k _
      exact same (by omega)
    rw [u];decide
  rw [if_pos e]
  have u : word wall j 8=word wall 123 8 := by
    apply sameWord
    intro k _
    exact same (by omega)
  rw [u];decide

private theorem noLater (a : Signature x j b) (d : Signature y i c)
    (m : Match x y R) (h : j+7≤R) : i≤j := by
  have := a.grid
  have := d.grid
  by_cases l : j<i
  · apply False.elim
    apply a.off
    rw [m.bits a.pos h]
    exact sameWord (fun k e => d.low _ (by omega))
  omega

theorem Signature.compare (a : Signature x j b) (d : Signature y i c)
    (m : Match x y R) (h : j+7≤R) : j=i ∧ (b ↔ c) := by
  have u := noLater a d m h
  have v := noLater d a m.swap (by omega)
  have e : j=i := by omega
  subst i
  refine ⟨rfl,?_⟩
  rw [←a.age,←d.age,m.bits a.pos h]

theorem signature (p : 0≤j) (g : j%143=20 ∨ j%143=123)
    (h : Base x j (38+j))
    (e : word x j 8≠(if j%143=123 then 144 else 124))
    (a : fresh j (word x j 8) ↔ b) : Signature x j b := by
  refine ⟨p,g,?_,by rw [wallBits j g];exact e,a⟩
  intro i l
  rw [h i l,wall]
  exact same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
