import Rule30.ForwardSliceFold

/-!
A physical sensor may take any walk with steps in {−1,0,1}.
It samples its own site and the site to its right. A left step
can introduce two rays, a pause one, and a right step none.
The second sensor can be omitted if there are no left steps.
-/
namespace Rule30.ForwardSlice
open Ruler (frame)

abbrev Walk := Nat → Nat
abbrev Samples := Nat → Bool × Bool

structure Legal (d : Walk) : Prop where
  home : d 0=0
  step : ∀ t, d t≤d (t+1) ∧ d (t+1)≤d t+2

def site (a : Int) (d : Walk) (t : Nat) := a-d t+t

def samples (x : Row) (a : Int) (d : Walk) : Samples :=
  fun t => (run x t (site a d t),run x t (site a d t+1))

def measure (d : Walk) (y : Samples) : Nat → Data
  | 0 => fun _ => (0,(y 0).1)
  | t+1 => fun k =>
    if k≤d t then measure d y t k
    else (t+1, if d (t+1)=k then (y (t+1)).1 else (y (t+1)).2)

def still (y : Lane) : Data := fun k => (k,y k)

def column (x : Row) (a : Int) : Lane := fun t => run x t a

variable {x y : Row} {a r : Int} {d : Walk} {t k : Nat}

theorem Legal.motion (h : Legal d) (a : Int) (t : Nat) :
    site a d t-1 ≤ site a d (t+1) ∧ site a d (t+1) ≤ site a d t+1 := by
  have := h.step t
  unfold site
  omega

theorem Legal.monotone (h : Legal d) {u v : Nat} (e : u≤v) : d u≤d v := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h' ih => exact Nat.le_trans ih (h.step _).1

theorem measured (h : Legal d) (x : Row) (a : Int) (e : k≤d t) :
    let b := measure d (samples x a d) t k
    b.1≤t ∧ b.2=ray x (a-k) b.1 := by
  induction t with
  | zero =>
    rw [h.home] at e
    have z : k=0 := by omega
    subst k
    simp [measure,samples,site,h.home,ray,frame]
  | succ t ih =>
    rw [measure]
    by_cases b : k≤d t
    · simpa only [if_pos b] using And.intro (Nat.le_succ_of_le (ih b).1) (ih b).2
    simp only [if_neg b,Nat.le_refl,true_and]
    unfold samples site ray frame
    dsimp only
    have := h.step t
    split <;> congr 1 <;> omega

theorem single (s : ∀ u, d (u+1)≤d u+1) (y z : Samples)
    (e : ∀ u≤t, (y u).1=(z u).1) (a : k≤d t) : measure d y t k=measure d z t k := by
  induction t with
  | zero => rw [measure,measure,e _ (Nat.le_refl _)]
  | succ t ih =>
    rw [measure,measure]
    dsimp only
    by_cases b : k≤d t
    · rw [if_pos b,if_pos b,ih (fun u g => e u (by omega)) b]
    have := s t
    simp only [if_neg b,if_pos (show d (t+1)=k by omega),e _ (Nat.le_refl _)]

theorem reached (d : Walk) (u v : Samples) (e : ∀ i≤t, u i=v i) :
    ∀ k≤d t, measure d u t k=measure d v t k := by
  induction t with
  | zero => intro k _; rw [measure,measure,e _ (Nat.le_refl _)]
  | succ t ih =>
    intro k _
    rw [measure,measure,e _ (Nat.le_refl _)]
    dsimp only
    split
    · exact ih (fun i y => e i (by omega)) k (by assumption)
    rfl

/-- The finite prefix of observations gives this entire moving ray,
including its past and future relative to the last sample. -/
theorem result (h : Legal d) (b : blank x a) (e : k≤d t) :
    read (measure d (samples x a d) t) k=ray x (a-k) := by
  let s := measure d (samples x a d) t
  let u : Data := fun i => ((s i).1,ray x (a-i) (s i).1)
  have p : covers u x a := by intro i;rfl
  have q : ∀ i≤k, s i=u i := by
    intro i z
    exact Prod.ext rfl (measured h x a (Nat.le_trans z e)).2
  exact (causal k q).trans (exact b p k)

theorem preserved (b : blank x a) (c : blank y a) (t : Nat) :
    (∀ i≥r, frame x t i=frame y t i) ↔ ∀ i≥r, x i=y i := by
  refine ⟨?_,fun h => Ruler.same h t⟩
  intro h i hi
  by_cases z : x=y
  · rw [z]
  obtain ⟨j,u⟩ := exists_rightmost z (fun l e => (b l e).trans (c l e).symm)
  by_cases e : j<i
  · exact u.2 i e
  exact False.elim ((Ruler.front u t).1 (h _ (by omega)))

theorem information (h : Legal d) (b : blank x a) (c : blank y a) (t u : Nat) :
    (∀ n≤t, samples x a d n=samples y a d n) ↔
      ∀ i≥a-d t, frame x u i=frame y u i := by
  constructor
  · intro e i hi
    by_cases lo : a<i
    · exact congrFun ((b.dark lo).trans (c.dark lo).symm) u
    let j := (a-i).toNat
    have l : j≤d t := by unfold j;omega
    have m := result h b l
    rw [causal _ (fun k w => reached d _ _ e k (Nat.le_trans w l)), result h c l,
      show a-↑j=i by unfold j;omega] at m
    exact congrFun m.symm u
  intro e n l
  have g := (preserved b c u).mp e
  have z := h.monotone l
  rw [samples,samples]
  exact Prod.ext (light_cone (fun i lo _ => g i (by unfold site at lo;omega)))
    (light_cone (fun i lo _ => g i (by unfold site at lo;omega)))

theorem stationary (x : Row) (a : Int) : covers (still (column x a)) x a := by
  intro k
  simp [still,column,ray,frame]

theorem vertical (b : blank x a) (c : blank y a) (t u : Nat) :
    (∀ n≤t, run x n a=run y n a) ↔
      ∀ i≥a-t, frame x u i=frame y u i := by
  constructor
  · intro e i hi
    by_cases lo : a<i
    · exact congrFun ((b.dark lo).trans (c.dark lo).symm) u
    let j := (a-i).toNat
    have m := exact b (stationary x a) j
    have v : ∀ k≤j, still (column x a) k=still (column y a) k := fun k h =>
      Prod.ext rfl (e k (by unfold j at h;omega))
    rw [causal _ v,exact c (stationary y a),show a-↑j=i by unfold j;omega] at m
    exact congrFun m.symm u
  intro e n l
  exact light_cone (fun i lo _ => (preserved b c u).mp e i (by omega))

end Rule30.ForwardSlice
