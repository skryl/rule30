import Rule30.WatchHeadRouteTime

/-!
A uniform early read and write for every selected depth. Read the
literal target before the control reaches it. At the short write time
it holds the Toffoli result. Its value at the next launch is exactly
the written value, although it may have changed between those times.
-/
namespace Rule30.HeadRoute
open Ruler (frame add same)
open HeadContact (single Clear probe)

private theorem bound_by_edge (i k : Nat) (h : k<15) (p : k<2*spacing i)
    (mark : (edge (spacing i)).testBit k=true) : gap i+2+k≤2*spacing i := by
  have g := single.clear (i+1) 1
  rw [Nat.mul_one,HeadContact.Train.phase,show single.period=1 by rfl,Nat.one_mul,
    show single.site=0 by rfl] at g
  change Clear (frame single.seed (spacing i)) 0 (single.distance (i+1)) at g
  have d := beyond i
  by_cases z : gap i+2+k≤2*spacing i
  · exact z
  have c := g (-2*↑(spacing i)+↑k) (by unfold gap at z;omega) (by omega)
  rw [profile_bit _ _ h,mark] at c
  contradiction

theorem timely (i : Nat) : writeAt (gap i)≤spacing i := by
  have r := positive i
  have tab : ∀ x : Fin 5, 0<x.val → writeAt x.val≤2*x.val ∧
      writeAt x.val≤8 := by decide +kernel
  match i with
  | 0 =>
    have h := bound_by_edge 0 1 (by decide) (by decide) (by decide +kernel)
    rw [show spacing 0=2 by decide] at h ⊢
    exact Nat.le_trans (tab ⟨gap 0,by omega⟩ r).1 (by simp;omega)
  | 1 =>
    have h := bound_by_edge 1 4 (by decide) (by decide) (by decide +kernel)
    rw [show spacing 1=4 by decide] at h ⊢
    exact Nat.le_trans (tab ⟨gap 1,by omega⟩ r).1 (by simp;omega)
  | 2 =>
    have h := bound_by_edge 2 10 (by decide) (by decide) (by decide +kernel)
    rw [show spacing 2=8 by decide] at h ⊢
    exact (tab ⟨gap 2,by omega⟩ r).2
  | n+3 =>
    have m : spacing (n+3)=2^n*16 := by rw [spacing,show n+3+1=n+4 by omega,Nat.pow_add]
    have p : 16≤spacing (n+3) := by have := Nat.two_pow_pos n;omega
    have e : (edge (spacing (n+3))).testBit 14=true := by
      rw [edge,if_neg (by omega),show spacing (n+3)%4=0 by omega]
      decide
    have h := bound_by_edge _ _ (by decide) (by omega) e
    have v := (short (gap (n+3))).2.1
    omega

variable {a b : Bool} {x y : Row} {i : Nat}

theorem Loaded.read (h : Loaded a b i x) :
    probe x 0 (gap i)=x (ray i) := by
  have g : Clear x 0 (gap i) := by
    intro j l u
    rw [Int.zero_sub] at l
    rw [h j l,(fields _ _).2.2.2 _ (.inl u)]
  simpa only [Int.zero_sub,ray] using g.read h.controls.1 (positive i)

theorem Loaded.write (h : Loaded a b i x) :
    frame x (writeAt (gap i)) (ray i)=apply a b (probe x 0 (gap i)) := by
  rw [h.read,h.compare]
  exact congrArg (fun z => x (ray i) ^^ z) (early a b _ (positive i))

theorem Loaded.cycle (h : Loaded a b i x) :
    let z := frame x (spacing i)
    Loaded a b i z ∧
    probe z 0 (gap i)=frame x (writeAt (gap i)) (ray i) ∧
    probe z 0 (gap i)=apply (x 1) (x 2) (probe x 0 (gap i)) := by
  dsimp only
  rw [h.back.read,h.gate,h.write,h.read,h.controls.2.1,h.controls.2.2]
  exact ⟨h.back,rfl,rfl⟩

/-- The gate can be repeated for arbitrarily long, for any old target
and any lower payload on the initial row. -/
theorem Loaded.reuse (h : Loaded a b i x) (m : Nat) :
    let r := frame x (spacing i*m)
    let s := frame x (spacing i*(m+1))
    probe s 0 (gap i)=frame x (spacing i*m+writeAt (gap i)) (ray i) ∧
    probe s 0 (gap i)=apply a b (probe r 0 (gap i)) := by
  have q := (h.always m).cycle
  dsimp only at q ⊢
  rw [Nat.mul_succ,add,add]
  rw [(h.always m).controls.2.1,(h.always m).controls.2.2] at q
  exact q.2

/-- Diagnostic dependency check. At the short write tick either
value could be supplied at the target and any data below it. The
recovered controls and subsequent read would follow that value. -/
theorem Loaded.transfer (h : Loaded a b i x)
    (above : ∀ j>ray i, y j=frame x (writeAt (gap i)) j) :
    let z := frame y (spacing i-writeAt (gap i))
    Loaded a b i z ∧ probe z 0 (gap i)=y (ray i) := by
  let t := spacing i-writeAt (gap i)
  have eq : frame (frame x (writeAt (gap i))) t=frame x (spacing i) := by
    rw [←add,Nat.add_sub_of_le (timely i)]
  have r : Loaded a b i (frame y t) := by
    intro j hj
    have u := same (a:=ray i+1) (fun k v => above k (by omega)) t j (by omega)
    rw [eq] at u
    exact u.trans (h.back j hj)
  refine ⟨r,?_⟩
  change probe (frame y t) 0 (gap i)=_
  rw [r.read,change above t,eq,h.gate,h.write,h.read]
  simp [Bool.xor_assoc]

end Rule30.HeadRoute
