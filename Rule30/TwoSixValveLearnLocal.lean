import Rule30.TwoSixValveLearnPermutation

/-!
An optimal private clock has no shallow firing test on a small
subset of its bits. This covers adaptive probes too. The queries
along the *positive* path must suffice to certify that path.
-/
namespace Rule30.Two.Six.Valve.Learn.Lower

variable {B w a : Nat} {d : Device (List Bool)}

theorem Exact.suffix (h : Exact d (2^w) B) (l : B≤a) : Exact d (2^w) a :=
  fun m e => h m (Nat.le_trans l e)

theorem fires (h : Exact d (2^w) B) (l : B≤a) {i : Nat} (b : i<2^w) :
    (d.step (a+2^w) (snap d (2^w) a i)).2=true ↔ i=0 := by
  have v : d.step (a+2^w) (snap d (2^w) a i)=d.run (a+i) (2^w-1-i+1) := by
    rw [Device.run,show a+i+(2^w-1-i)+1=a+2^w by omega]
    rfl
  rw [v,h (a+i) (by omega) _ (by omega) (by omega)]
  omega

theorem unique (h : Exact d (2^w) B) (f : Fixed d w) (l : B≤a)
    {x : List Bool} (e : x.length=w) :
    (d.step (a+2^w) x).2=true ↔ x=snap d (2^w) a 0 := by
  obtain ⟨i,b,y⟩ := full (h.suffix l) (fun _ _ => f _ _) x e
  rw [← y,fires h l b]
  exact ⟨fun t => t ▸ rfl,distinct (h.suffix l) b (Nat.two_pow_pos _)⟩

/-- On an input x, knowing the bits indexed by qs forces a
positive answer regardless of all other bits of the same clock. -/
def Confirms (d : Device (List Bool)) (t : Nat) (x : List Bool) (qs : List Nat) :=
  ∀ y : List Bool, y.length=x.length → (∀ i∈qs, y[i]?=x[i]?) → (d.step t y).2=true

theorem all_bits (h : Exact d (2^w) B) (f : Fixed d w) (l : B≤a)
    {x : List Bool} (e : x.length=w) {qs : List Nat} (q : Confirms d (a+2^w) x qs)
    (i : Nat) (b : i<w) : i∈qs := by
  have r := (unique h f l e).mp (q x rfl (fun _ _ => rfl))
  apply Classical.byContradiction
  intro miss
  have t : i<x.length := by omega
  let y := x.set i (!x[i])
  have len : y.length=x.length := List.length_set
  have u := q y len (fun j v => List.getElem?_set_ne (i:=i) (j:=j) (fun eq => miss (eq.symm ▸ v)))
  have s := ((unique h f l (len.trans e)).mp u).trans r.symm
  have z := congrArg (fun xs : List Bool => xs[i]?) s
  change (x.set i (!x[i]))[i]?=x[i]? at z
  rw [List.getElem?_set_self t,List.getElem?_eq_getElem t] at z
  cases bx : x[i] <;> simp [bx] at z

theorem probes (h : Exact d (2^w) B) (f : Fixed d w) (l : B≤a)
    {x : List Bool} (e : x.length=w) {qs : List Nat} (q : Confirms d (a+2^w) x qs) :
    w≤qs.length := Mux.cover_size (all_bits h f l e q)

/-- A possibly time-varying assignment of private bits to physical
sites, allowing copies and free access to all shared ambient data.
A radius-r output gate can read at most 2r+1 private bits. -/
theorem radius (h : Exact d (2^w) B) (f : Fixed d w) (l : B≤a)
    {x : List Bool} (e : x.length=w) (j : Int) (r : Nat) (site : Int → Nat)
    (q : ∀ y : List Bool, y.length=w →
      (∀ k : Int, j-r≤k → k≤j+r → y[site k]?=x[site k]?) →
      (d.step (a+2^w) y).2=true) : w≤2*r+1 := by
  let qs := List.ofFn fun i : Fin (2*r+1) => site (j-r+i.val)
  have c : Confirms d (a+2^w) x qs := by
    intro y len agree
    apply q y (len.trans e)
    intro k lo hi
    apply agree
    apply List.mem_ofFn.mpr
    refine ⟨⟨(k-(j-r)).toNat,by omega⟩,?_⟩
    exact congrArg site (by dsimp;omega)
  simpa only [qs,List.length_ofFn] using probes h f l e c

end Rule30.Two.Six.Valve.Learn.Lower
