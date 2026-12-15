import Rule30.WatchHeadCanalDiagonalChoices

/-! Exclusion of the three unordered pairs left by the transition test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

variable {r p q : Int} {x y : Row}

private theorem check (a : Track x r p 0 22) (b : Track y r q 0 22)
    (h : Rightmost y x r) (n t i j : Nat) (l : t+n+1≤22)
    (u : ((p-40*↑t)%533).toNat=i) (v : ((q-40*↑t)%533).toNat=j)
    (f : ∀ z : Fin (2^(2*n+2)), (visit n i z.val && visit n j (z.val ^^^ 1))=false) :
    False := by
  have m := visits a n (Nat.zero_le t) l
  have g := visits b n (Nat.zero_le t) l
  rw [u] at m
  rw [v,reversed (Ruler.front h t) (by omega)] at g
  have e := f ⟨word (frame x t) r (2*n+2),short ..⟩
  dsimp only at e
  rw [m,g] at e
  contradiction


theorem reject (a : Track x r p 0 22) (b : Track y r q 0 22)
    (h : Rightmost y x r) (v : Choice p q) : False := by
  rcases v with v|v|v
  · exact check a b h 2 7 159 211 (by decide) (by omega) (by omega) narrow
  · exact check a b h 2 8 159 211 (by decide) (by omega) (by omega) narrow
  exact check a b h 4 13 156 421 (by decide) (by omega) (by omega) long

theorem separate (a : Track x r p 0 22) (b : Track y r q 0 22) :
    ¬Rightmost y x r := by
  intro h
  rcases choices a b h with v|v
  · exact reject a b h v
  exact reject b a ⟨Ne.symm h.1,fun i l => (h.2 i l).symm⟩ v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
