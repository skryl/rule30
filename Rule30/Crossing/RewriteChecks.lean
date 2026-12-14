import Rule30.Crossing.RewriteImage

/-!
A diagnostic can flip any subset of the first data bits all on a
single row and any subset of the second bits eight ticks later.
Every local write, handoff and NAND rule remains exact. With both
masks empty these are ordinary Rule 30 snapshots.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Switch (Pair tap)

def patch (x : Row) (f : Nat → Pair) : Nat → Row
  | 0 => x
  | n+1 => tap (tap (patch x f n) (ray n) (f n).1) (ray n+4) (f n).2

theorem patch_empty (x : Row) (n : Nat) :
    patch x (fun _ => (false,false)) n = x := by
  induction n with
  | zero => rfl
  | succ n ih => funext j;simp [patch,ih,tap]

private theorem disjoint {i j : Nat} (ne : i ≠ j) {r : Int} (lo : -46 ≤ r) (hi : r ≤ 14) :
    ray i+r ≠ ray j ∧ ray i+r ≠ ray j+4 := by
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · have := apart e;omega
  · have := apart e;omega

private theorem later (x : Row) (f : Nat → Pair) {i n : Nat} (le : n ≤ i)
    {r : Int} (lo : -46 ≤ r) (hi : r ≤ 14) :
    patch x f n (ray i+r) = x (ray i+r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := disjoint (i:=i) (j:=n) (by omega) lo hi
    simp [patch,tap,h.1,h.2,ih (by omega)]

theorem at_address (x : Row) (f : Nat → Pair) {i n : Nat} (le : i ≤ n)
    (r : Int) (lo : -46 ≤ r) (hi : r ≤ 14) :
    atSite (patch x f (n+1)) (ray i) r = change (atSite x (ray i)) (f i).1 (f i).2 r := by
  induction le with
  | refl =>
    simp [atSite,patch,tap,change,later x f (Nat.le_refl _) lo hi,
      show ray i+r=ray i ↔ r=0 by omega,show ray i+r=ray i+4 ↔ r=4 by omega]
  | @step n le ih =>
    have h := disjoint (i:=i) (j:=n+1) (Nat.ne_of_lt (Nat.lt_succ_of_le le)) lo hi
    rw [←ih]
    simp [atSite,patch,tap,h.1,h.2]

theorem patch_mark {x : Row} {a d k : Bool} {i n : Nat}
    (h : Mark (atSite x (ray i)) a d k) (f : Nat → Pair) (le : i ≤ n) :
    Mark (atSite (patch x f (n+1)) (ray i)) (a ^^ (f i).1) (d ^^ (f i).2) k := by
  have p := h.edit (f i).1 (f i).2
  constructor
  · intro j hj
    rw [at_address x f le _ (by change -46 ≤ -(46:Int)+_;omega)
      (by change -(46:Int)+_≤14;change j<46 at hj;omega)]
    exact p.1 _ hj
  intro j hj
  rw [at_address x f le _ (by omega) (by omega)]
  exact p.2 _ hj

theorem patch_finish {x : Row} {a d k : Bool} {i n : Nat}
    (h : Mark (atSite x (ray i)) a d k) (g : Nat → Pair) (le : i ≤ n) :
    let y := atSite (patch (front x 8) g (n+1)) (ray i)
    let c := a ^^ d ^^ (g i).1
    Switch.bank y c (d ^^ (g i).2) ∧
    Switch.bank (finish y) false (nand c d) := by
  let y := atSite (patch (front x 8) g (n+1)) (ray i)
  have z := h.present
  have w := rewrite h.next (g i).1 (g i).2
  have cmd : (rest a d).Present y := by
    intro j hj
    rw [show y=atSite (patch (front x 8) g (n+1)) (ray i) from rfl,
      at_address _ g le _ (by change -46 ≤ -(46:Int)+_;omega)
        (by change -(46:Int)+_≤14;change j<46 at hj;omega),
      ←same _ _ _ _ (by change -(46:Int)+_<0;change j<46 at hj;omega)]
    rw [second,Connect.local_eq] at z
    exact z j hj
  have data : Switch.bank y (a ^^ d ^^ (g i).1) (d ^^ (g i).2) := by
    intro j hj
    rw [show y=atSite (patch (front x 8) g (n+1)) (ray i) from rfl,
      at_address _ g le _ (by omega) (by omega)]
    rw [second,Connect.local_eq] at w
    exact w j hj
  exact ⟨data,finish_gate cmd data⟩

/-- One pair of globally simultaneous interventions. The two inputs
of each NAND are the low result at +8 and the high result at +0. -/
theorem concurrent (v : Bool) (as : List Pair) (a b : Bool) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) (f g : Nat → Pair) :
    let x := board v (as++(a,b)::ps)
    let y := patch (front x (sweep n+35)) f (n+1)
    let z := patch (front y 8) g (n+1)
    let i := as.length
    let r := a ^^ (f i).1
    let d := b ^^ send v as ^^ (f i).2
    let c := r ^^ d ^^ (g i).1
    Switch.bank (atSite y (ray i)) r d ∧
    Switch.bank (atSite z (ray i)) c (d ^^ (g i).2) ∧
    Switch.bank (atSite (front z 27) (ray i-46)) false (nand c d) := by
  have h := (marked v as a b ps n le).2
  have p := patch_mark h f le
  have q := patch_finish p g le
  refine ⟨p.packet,q.1,?_⟩
  have r := q.2
  rw [finish,Connect.local_eq] at r
  have eq (u : Row) (j : Int) :
      atSite (atSite u j) (-46) = atSite u (j-46) := by
    funext l;rw [atSite,atSite,atSite];congr 1;omega
  rw [eq] at r
  exact r

end Rule30.PhaseReader.Memory.Route.Double
