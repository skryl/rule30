import Rule30.TrackSpoolAct

/-! After changing one generated X contact, every strictly later
display of that lane follows the alternate input, up to the depth
bound. The other lanes are causally untouched. -/
namespace Rule30.TrackSpool.Depth
open Front
set_option Elab.async false
set_option maxHeartbeats 1500000

def Future (j k : Nat) (y : Bool) := j<k ∨ (j=k ∧ y=true)
def edit (x : Row) (z : Int) (d j : Nat) (a : Bool) :=
  pulse z (boundary (live d j) false) (run x (clock d j false)) a
def resume (x : Row) (z : Int) (d j : Nat) (a : Bool) (k : Nat) (y : Bool) :=
  run (edit x z d j a) (clock d k y-clock d j false)

variable {d j k i r : Nat} {a b y : Bool} {x : Row} {z : Int}

theorem scale (d : Nat) (l : j<k) : live d j*2≤live d k := by
  rw [←twice]
  exact Nat.pow_le_pow_right (by decide) (show d+(j+1)≤d+k by omega)

theorem after (d : Nat) (q : Future j k y) :
    boundary (live d j) false<boundary (live d k) y := by
  rcases q with l|⟨rfl,rfl⟩
  · have h := scale d l
    have p := (sizes d j).1
    cases y <;> simp only [boundary,Bool.false_eq_true,↓reduceIte] <;> omega
  exact (timing (sizes _ _).1).1

theorem forwardRank (d : Nat) (q : Future j k y)
    (l : i<live d k) (h : r<(if y then 5 else 2)) :
    boundary (live d j) false<rank (live d k) y i r := by
  rcases q with p|⟨rfl,rfl⟩
  · have g := scale d p
    have a := (sizes d j).1
    cases y <;> simp only [rank,boundary,Bool.false_eq_true,↓reduceIte] <;> split <;> omega
  exact fresh l h

theorem backRank (d : Nat) (q : Future j k y) (l : i<cold d k) :
    boundary (live d j) false<inverse (live d k) y i := by
  have g := (sizes d k).2.2
  rcases q with p|⟨rfl,rfl⟩
  · have t := scale d p
    have a := (sizes d j).1
    cases y <;> simp only [inverse,boundary,Bool.false_eq_true,↓reduceIte]
    · omega
    split <;> omega
  exact coldFresh (by omega)

theorem change (g : near x d z b) (q : Future j k y) (l : k≤d+1) (a : Bool) :
    Shows (resume x z d j a k y) z (live d k) (cold d k) y a := by
  have e : Together x (Front.initial z b) z d 0 := by
    intro i v p
    exact g _ (by omega) (by omega)
  have f := togetherAfter e (clock d j false)
  rw [Nat.zero_add] at f
  have v := togetherAfter (togetherWrite f (boundary (live d j) false) a)
    (clock d k y-clock d j false)
  have s : clock d j false<clock d k y := strictly (after d q)
  rw [Nat.add_sub_of_le (Nat.le_of_lt s)] at v
  apply propagate v l
  have t := later (set (installed z (boundary (live d j) false) b) a)
    (Nat.le_of_lt (after d q))
  let w := between (pulse z (boundary (live d j) false)
    (Front.row z b (boundary (live d j) false)) a)
    (boundary (live d j) false) (boundary (live d k) y)
  change Shows w z _ _ y a
  have p : East w (Front.base z (boundary (live d k) y)) := t.1.1
  constructor
  · rw [phaseAt,p _ (by omega),Pulse.base,decide_eq_true (by omega)]
  · intro i _ r _
    rw [zero,p _ (by omega),Pulse.base,decide_eq_false];omega
  · intro i h r f
    exact (t.2 _ (forwardRank _ q h f) (brightFits h f)).1
  intro i h
  have m := (sizes d k).2.2
  exact (t.2 _ (backRank _ q h) (darkFits (by omega))).2

theorem contactBounds (d j : Nat) (l : j≤d+1) (z : Int) :
    let p := boundary (live d j) false
    z-↑(radius d)≤site z p p ∧ site z p p<z := by
  have t := timeBound d j l false
  unfold date stamp at t
  dsimp only
  rw [latest]
  unfold edge radius
  omega

theorem disjoint {n : Nat} (u : i≠n) (z : Int) (d : Nat) :
    center d z i+↑(radius d)<center d z n-↑(radius d) ∨
    center d z n+↑(radius d)<center d z i-↑(radius d) := by
  have p := tall d
  rcases Nat.lt_or_gt_of_ne u with a|a
  · have h := gap d z a
    unfold pitch at h;omega
  have h := gap d z a
  unfold pitch at h;omega

theorem other {n : Nat} (g : near x d (center d z i) b) (u : i≠n)
    (q : Future j k y) (l : k≤d+1) (a : Bool) :
    Shows (resume x (center d z n) d j a k y) (center d z i) (live d k) (cold d k) y b := by
  have p := disjoint u z d
  have q' := contactBounds d j (by unfold Future at q;omega) (center d z n)
  have h : Together (edit x (center d z n) d j a) (run x (clock d j false)) (center d z i) d
      (clock d j false) := by
    intro t v w
    rw [edit,pulse,Window.setAt,if_neg (by omega)]
  have t := togetherAfter h (clock d k y-clock d j false)
  have e : clock d j false<clock d k y := strictly (after d q)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)] at t
  exact propagate t l (displayed g l y)

end Rule30.TrackSpool.Depth
