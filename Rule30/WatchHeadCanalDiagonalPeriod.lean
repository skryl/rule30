import Rule30.WatchHeadCanalDiagonalPhase

/-! The period of every pair of Fast Queue rays divides a power-of-two
multiple of the strobe. An exact moving Canal wall constrains the
odd factors of this strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

open Fast (Clock)
variable {r p : Int} {x : Row} {A D H : Nat}

theorem multiple (a : Track x r p A D)
    (m : ∀ t, frame x (t+H) (r-1)=frame x t (r-1) ∧
      frame x (t+H) (r-2)=frame x t (r-2))
    (l : A+H+17≤D) : H%533=0 := by
  have e : (p-1-40*↑(A+H:Nat))%533=(p-1-40*↑A)%533 := by
    apply identify
    intro k b
    have h := m (A+k)
    have u := a (A+k+H) (by omega) (by omega)
    have v := a (A+k) (by omega) (by omega)
    rw [u.1,u.2,v.1,v.2] at h
    change bit (p+ -40*↑(A+k+H:Nat)-1)=bit (p+ -40*↑(A+k:Nat)-1) ∧
      bit (p+ -40*↑(A+k+H:Nat)-2)=bit (p+ -40*↑(A+k:Nat)-2) at h
    constructor
    · exact (same (by omega)).trans (h.1.trans (same (by omega)))
    exact (same (by omega)).trans (h.2.trans (same (by omega)))
  omega


theorem forced (c : Clock) (j : Nat) (a : Track c.x r p A D) (u : c.tap j<r-2)
    (l : A+c.P*2^j+17≤D) : c.P%533=0 := by
  have h : (c.P*2^j)%533=0 := by
    apply multiple a _ l
    intro t
    rw [Nat.add_comm,Ruler.add]
    have w := Ruler.front (c.change j) t
    exact ⟨w.2 _ (by omega),w.2 _ u⟩
  clear l u
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    rw [Nat.pow_succ,←Nat.mul_assoc] at h
    omega

theorem cross (c : Clock) (j : Nat) : c.tap j+↑j≤c.tap 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have w := c.decrease j
    omega

theorem anywhere (c : Clock) (m : c.P%533≠0) (a : Track c.x r p A D) :
    D<A+c.P*2^(c.tap 0-r+3).toNat+17 := by
  let j := (c.tap 0-r+3).toNat
  apply Nat.lt_of_not_ge
  intro l
  apply m
  apply forced c j a _ l
  have v := cross c j
  dsimp [j] at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
