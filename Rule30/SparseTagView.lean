import Rule30.SparseTagMount

/-!
A certified finite window. To return an answer require 128 zero
cells beginning at q, with 30000(q+1) within the visible radius.
The choice q grows with the radius, so this test eventually reaches
the blank exterior. All successful tests see the actual rightmost one.
-/
namespace Rule30.SparseTag.Preview

open Plan.Target (window)

def view (v : Bits) : Row :=
  let r := v.length/2
  fun i => v[(i+↑r).toNat]?.getD false

def site (r : Nat) := r/30000-1
def certified (v : Bits) : Prop :=
  let r := v.length/2
  30000≤r ∧ ∀ i : Fin 128, view v (↑(site r)+↑i.val)=false

instance (v : Bits) : Decidable (certified v) := by
  unfold certified
  infer_instance

def Fits (x y : Row) (r : Nat) := ∀ i : Int, 0≤i → i≤r → x i=y i

theorem extent (x : Row) (r : Nat) : (window x r).length/2=r := by
  rw [window,List.length_ofFn];omega

theorem viewAgrees (x : Row) (r : Nat) : Fits (view (window x r)) x r := by
  intro i a b
  unfold view
  simp only [extent]
  rw [List.getElem?_eq_getElem (by rw [window,List.length_ofFn];omega)]
  simp only [Option.getD_some,window,List.getElem_ofFn]
  congr 1;omega

theorem check (x : Row) (r : Nat) :
    certified (window x r) ↔ 30000≤r ∧ Blank x (site r) := by
  simp only [certified,extent]
  apply and_congr_right
  intro a
  constructor
  · intro h i l
    rw [←viewAgrees x r (↑(site r)+↑i) (by omega) (by unfold site;omega)]
    exact h ⟨i,l⟩
  intro h i
  rw [viewAgrees _ _ _ (by omega) (by unfold site;omega)]
  exact h _ i.isLt

theorem Fits.last {x y : Row} {r : Nat} (h : Fits x y r) : Archive.last x r=Archive.last y r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have a := ih (fun i b l => h i b (by omega))
    rw [Archive.last,Archive.last,h _ (by omega) (by omega),a]

theorem Fits.get {x y : Row} {r : Nat} (h : Fits x y r) {p : Nat} (b : p≤r) :
    Archive.get x p=Archive.get y p := by
  have e : Archive.rays x p (p+1)=Archive.rays y p (p+1) := by
    apply List.ext_getElem
    · rw [lengthRays,lengthRays]
    intro i l u
    rw [indexRays,indexRays]
    rw [lengthRays] at l
    exact h _ (by omega) (by omega)
  rw [Archive.get,Archive.get,e]

def snapshot (w : Bits) (d : Nat) := run (code.row w) (age w.length d)

def sufficient (w : Bits) (d : Nat) := 30000*(edge w+age w.length d+2)

theorem visible (w : Bits) (d : Nat) {r : Nat} (l : sufficient w d≤r) :
    certified (window (snapshot w d) r) := by
  rw [check]
  unfold sufficient at l
  refine ⟨by omega,fun i _ => ?_⟩
  exact ((stored w).tip.after _).2 _ (by unfold site;omega)

def retrieve (v : Bits) : Bits × Nat :=
  let x := view v
  let p := Archive.last x (v.length/2)
  let w := Archive.get x p
  (w,p-edge w)

theorem found {w : Bits} {d r : Nat} (p : prior w d)
    (h : certified (window (snapshot w d) r)) :
    retrieve (window (snapshot w d) r)=(w,age w.length d) := by
  obtain ⟨u,a⟩ := (check _ _).mp h
  have m := (intact w).radius p a
  have g : edge w+age w.length d≤r := by unfold site at m;omega
  have e := ((stored w).tip.after (age w.length d)).locate g
  unfold retrieve
  simp only [extent,(viewAgrees _ r).last,snapshot,e]
  rw [(viewAgrees _ _).get g,(stored w).restored,Nat.add_sub_cancel_left]

def depth (n t : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if age n (d+1)=t then d+1 else depth n t d

theorem increasing (n j k : Nat) (h : j<k) : age n j<age n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [step,span]
    by_cases z : j=k
    · rw [z];omega
    have := ih (by omega)
    omega

theorem recovered (n d m : Nat) (a : d≤m) : depth n (age n d) m=d := by
  induction m with
  | zero => rw [depth];omega
  | succ m ih =>
    rw [depth]
    by_cases z : d=m+1
    · subst d;rw [if_pos rfl]
    rw [if_neg (Nat.ne_of_gt (increasing n d (m+1) (by omega))),ih (by omega)]

def observe (v : Bits) : Option Frame :=
  if certified v then
    let (w,t) := retrieve v
    some (stage w (depth w.length t t))
  else none

theorem reading {w : Bits} {d : Nat} (p : prior w d) (r : Nat) :
    observe (window (snapshot w d) r)=
      if certified (window (snapshot w d) r) then some (stage w d) else none := by
  unfold observe
  split
  · rename_i h
    rw [found p h]
    simp only [recovered w.length d _ (show d≤age w.length d by unfold age;omega)]
  rfl

theorem eventually {w : Bits} {d : Nat} (p : prior w d) {r : Nat}
    (l : sufficient w d≤r) : observe (window (snapshot w d) r)=some (stage w d) := by
  rw [reading p,if_pos (visible w d l)]

theorem unique {w : Bits} {d r : Nat} (p : prior w d) {v : Frame}
    (a : observe (window (snapshot w d) r)=some v) : v=stage w d := by
  rw [reading p] at a
  split at a
  · exact (Option.some.inj a).symm
  contradiction

end Rule30.SparseTag.Preview
