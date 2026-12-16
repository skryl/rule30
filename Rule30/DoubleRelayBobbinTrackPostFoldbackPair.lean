import Rule30.DoubleRelayBobbinTrackPostSeamPeriod

/-! Backward motion of two candidate two-bit states. Their unordered
comparison retains four classes. The first three are the ones in which
a disagreement can still survive the following step. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

abbrev Pair := Bool × Bool

def cell (x : Row) (j : Int) : Pair := (x j,x (j+1))
def prev (b : Bool) (w : Pair) : Pair := (b ^^ (w.1 || w.2), w.1)

theorem earlier (x : Row) (j : Int) :
    cell x (j-1)=prev (Rule30.step x j) (cell x j) := by
  simp [cell,prev,Rule30.step,localRule]

def key (w : Pair) : Nat := 2*w.1.toNat + w.2.toNat

/-- In increasing binary order the pairs are 01, 02/03, 12/13, 23.
All equal pairs are included in the last, immediately collapsing class. -/
def shape (u v : Pair) : Fin 4 :=
  if u=v then 3
  else if !u.1 && !v.1 then 0
  else if u.1 && v.1 then 3
  else if (if u.1 then v.2 else u.2) then 2
  else 1

def change (b : Bool) (q : Fin 4) : Fin 4 :=
  if q=0 then 1 else if q=1 then (if b then 2 else 1)
  else if q=2 ∧ b=true then 0 else 3

theorem change_shape (b : Bool) (u v : Pair) :
    shape (prev b u) (prev b v)=change b (shape u v) := by
  obtain ⟨a,c⟩ := u
  obtain ⟨d,e⟩ := v
  cases a <;> cases c <;> cases d <;> cases e <;> cases b <;> rfl

theorem distinct {b : Bool} {u v : Pair} (l : prev b u≠prev b v) :
    shape u v≠3 := by
  obtain ⟨a,c⟩ := u
  obtain ⟨d,e⟩ := v
  revert l
  cases a <;> cases c <;> cases d <;> cases e <;> cases b <;> decide

def rank (p q r : Fin 4) : Nat :=
  if p=3 ∨ q=3 ∨ r=3 then 0
  else if p=0 then (if r<2 then 3 else if q<2 then 2 else 1)
  else if p=1 then (if r<2 ∧ q≠1 then 5 else if q<2 then 2 else 1)
  else if q<2 ∧ r<2 then 4 else 1

def level (u v : Pair) (q r : Fin 4) : Nat :=
  if key u<key v then rank (shape u v) q r else rank (shape u v) r q

/-- The potential cannot increase going west, and every true output
spends at least one unit while all three comparisons stay distinct. -/
theorem decrease (b : Bool) (u v : Pair) (q r : Fin 4)
    (d : shape u v≠3) (e : q≠3) (f : r≠3) :
    level (prev b u) (prev b v)
      (change (prev b u).1 q) (change (prev b v).1 r)+b.toNat ≤
    level u v q r := by
  obtain ⟨a,c⟩ := u
  obtain ⟨s,t⟩ := v
  revert d e f
  revert b a c s t q r
  decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
