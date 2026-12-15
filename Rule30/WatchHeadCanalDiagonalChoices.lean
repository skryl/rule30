import Rule30.WatchHeadCanalDiagonalEdge

/-! Two different moving wall fragments whose rows differ at a
rightmost bit directly beside the wall could start at only six
ordered pairs of phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

variable {r p q : Int} {x y : Row}

theorem linked (a : Track x r p 0 22) (b : Track y r q 0 22)
    (h : Rightmost y x r) (t : Nat) (l : t≤21) :
    (allowed ((q-p)%533).toNat (word (frame x t) r 2)).testBit
      ((p-40*↑t)%533).toNat=true := by
  have u := permitted b (Nat.zero_le t) (by omega)
  rw [reversed (Ruler.front h t) (by decide)] at u
  apply support (show word (frame x t) r 2<4 from short ..) (by omega) (by omega)
    (permitted a (Nat.zero_le t) (by omega))
  rwa [show (((p-40*↑t)%533).toNat+((q-p)%533).toNat)%533=
    ((q-40*↑t)%533).toNat by omega]

theorem surviving (a : Track x r p 0 22) (b : Track y r q 0 22)
    (h : Rightmost y x r) :
    (rare ((q-p)%533).toNat).testBit (p%533).toNat=true := by
  have v := exceptions ⟨((q-p)%533).toNat,by omega⟩
  dsimp only at v
  rw [←v]
  apply scan
  intro t l


  apply transition (z:=word (frame x t) r 4) (short ..) (by omega)
  · rw [show 4=2^2 by decide,trimmed _ _ (by decide)]
    exact linked a b h t (by omega)
  have w : hop (word (frame x t) r 4)%4=word (frame x (t+1)) r 2 :=
    (forward x t r 2).symm
  rw [w,show (((p-40*↑t)%533).toNat+493)%533=
    ((p-40*↑(t+1:Nat))%533).toNat by omega]
  exact linked a b h _ (by omega)

def Choice (p q : Int) :=
  (p%533=439 ∧ q%533=491) ∨
  (p%533=479 ∧ q%533=531) ∨
  (p%533=143 ∧ q%533=408)

set_option exponentiation.threshold 1024 in
theorem choices (a : Track x r p 0 22) (b : Track y r q 0 22)
    (h : Rightmost y x r) : Choice p q ∨ Choice q p := by
  have v := surviving a b h
  unfold Choice
  unfold rare at v
  split at v
  · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at v
    left
    rcases v with v|v
    · left;constructor <;>omega
    right;left;constructor <;>omega
  split at v
  · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at v
    right
    rcases v with v|v
    · left;constructor <;>omega
    right;left;constructor <;>omega
  split at v
  · rw [Nat.testBit_two_pow,decide_eq_true_eq] at v
    left;right;right;constructor <;>omega
  split at v
  · rw [Nat.testBit_two_pow,decide_eq_true_eq] at v
    right;right;right;constructor <;>omega
  simp at v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
