import Rule30.ForwardLocalWindow

/-!
Resume at the actual rays of the preceding signal. Move left
while the pair reads 01, counting each such tick. At the first
departure the count is the exact delay needed by the zero meter.
-/
namespace Rule30.ForwardLocal
open ForwardDelay (view)
open ForwardPulse (rail)
open ForwardTandem (Aligned Cursor Film)
open ForwardDuet (distance)
open Rotor.Front.Pair.Compass
open CTS (Program)

inductive Locate : Nat → Row → Nat → Row → Bool → Prop
  | right {h x} : x 0=false → Locate h x h x false
  | left {h x} : x 0=true → x (-1)=true → Locate h x h x true
  | go {h x k y l} : x 0=true → x (-1)=false →
      Locate (h+1) (view x 1 (-2)) k y l → Locate h x k y l

variable {x y z : Row} {l r : Bool} {h k n : Nat}

theorem Locate.unique (f : Locate h x k y l) (g : Locate h x n z r) :
    k=n ∧ y=z ∧ l=r := by
  induction f with
  | right h => cases g <;> simp_all
  | left h v => cases g <;> simp_all
  | go h v _ ih =>
    cases g with
    | right k | left _ k => simp_all
    | go _ _ g => exact ih g

theorem Locate.count (f : Locate h x k y l) : h≤k := by
  induction f with
  | right | left => exact Nat.le_refl _
  | go _ _ _ ih => omega

variable {p : Program} {L : Film} {a : Cursor} {s : Nat}

theorem located (f : Aligned p L a s) (u : n≤lag a) :
    Locate n (view (L a.time) n (rail (-2) n)) (lag a) (contact L a) (left a) := by
  have t := (ForwardDuet.gap f).contact (ForwardDuet.live f)
  induction d : lag a-n generalizing n with
  | zero =>
    rw [show n=lag a by omega]
    have q := ForwardPulse.pair (L a.time) (-2) (lag a)
    by_cases e : distance a%2=0
    · have j := t.2
      rw [if_pos e] at j
      rw [left,decide_eq_false (by omega)]
      exact .right (q.2.trans j)
    have j := t.2
    rw [if_neg e] at j
    rw [left,decide_eq_true (by omega)]
    exact .left (q.2.trans j.2) (q.1.trans j.1)
  | succ m ih =>
    have e : n<lag a := by omega
    have j := t.1 n e
    have q := ForwardPulse.pair (L a.time) (-2) n
    refine .go (q.2.trans j.2) (q.1.trans j.1) ?_
    rw [ForwardDelay.move,show rail (-2) n+ -2=rail (-2) (n+1) by unfold rail;omega]
    exact ih (by omega) (by omega)

end Rule30.ForwardLocal
