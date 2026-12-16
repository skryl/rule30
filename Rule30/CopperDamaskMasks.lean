import Rule30.CopperDamaskLanes

/-! Each symbol controls disjoint initial masks even when the same symbol is queried many times. The owner of a site is independent of all data values. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

variable {α : Type}

def Sparse (n : Nat) (f : List α → Script) :=
  ∃l,(∀w : List α,w.length=n → (f w).length=l) ∧
    ∀i : Nat,∃j : Nat,∀u v : List α,u.length=n → v.length=n → u[j]?=v[j]? → (f u)[i]?=(f v)[i]?

theorem Sparse.add {n : Nat} {f g : List α → Script} (a : Sparse n f) (b : Sparse n g) :
    Sparse n (fun w => f w++g w) := by
  obtain ⟨l,h,p⟩ := a
  obtain ⟨m,e,q⟩ := b
  refine ⟨l+m,fun w t => by rw [List.length_append,h _ t,e _ t],?_⟩
  intro i
  by_cases t : i<l
  · obtain ⟨j,d⟩ := p i
    refine ⟨j,fun u v r s z => ?_⟩
    rw [List.getElem?_append_left (by rw [h _ r];omega),
      List.getElem?_append_left (by rw [h _ s];omega),d _ _ r s z]
  obtain ⟨j,d⟩ := q (i-l)
  refine ⟨j,fun u v r s z => ?_⟩
  rw [List.getElem?_append_right (by rw [h _ r];omega),
    List.getElem?_append_right (by rw [h _ s];omega),h _ r,h _ s,d _ _ r s z]

theorem fixed (n : Nat) (u : Script) : Sparse (α:=α) n (fun _ => u) :=
  ⟨u.length,fun _ _ => rfl,fun _ => ⟨0,fun _ _ _ _ _ => rfl⟩⟩

theorem oneLetter (n j l : Nat) (f : List α → Script) (h : ∀w,(f w).length=l)
    (g : ∀u v : List α,u[j]?=v[j]? → f u=f v) : Sparse n f :=
  ⟨l,fun w _ => h w,fun _ => ⟨j,fun u v _ _ e => by rw [g u v e]⟩⟩

variable (k : Kit α)

theorem walkOnly (u v : List α) (l : u.length=v.length) (j : Nat)
    (h : u[j/4]?=v[j/4]?) : (walk k u)[j]?=(walk k v)[j]? := by
  induction u generalizing v j with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at l
    | cons y v =>
      have sz (a : α) : (probe k a).length=4 := rfl
      simp only [walk,List.flatMap_cons]
      by_cases e : j<4
      · rw [Nat.div_eq_of_lt e,List.getElem?_cons_zero,List.getElem?_cons_zero] at h
        rw [List.getElem?_append_left (by rw [sz];omega),
          List.getElem?_append_left (by rw [sz];omega),Option.some.inj h]
      rw [List.getElem?_append_right (by rw [sz];omega),
        List.getElem?_append_right (by rw [sz];omega),sz,sz]
      rw [show j/4=(j-4)/4+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ] at h
      exact ih v (by simpa using l) _ h

theorem feedOnly (n i : Nat) : Sparse n (fun w => (feed k w i).map delta) := by
  refine ⟨n,fun w t => by rw [List.length_map,feedSize,t],?_⟩
  intro j
  refine ⟨j,fun u v r s z => ?_⟩
  simp only [feed,List.getElem?_map,List.getElem?_append,List.length_map,List.length_take,r,s,
    List.getElem?_take,z]

theorem oneOnly (n : Nat) (t : Port) : Sparse n (fun w => one k w t) := by
  obtain ⟨b,i,j⟩ := t
  have l : ∀u v : List α,u[i]?=v[i]? → ask k u b i j=ask k v b i j := by
    intro u v h;funext p;rw [ask,ask,h]
  unfold one query start
  apply Sparse.add
  · apply Sparse.add
    · apply Sparse.add
      · apply Sparse.add
        · apply oneLetter n i 2 _ (fun _ => rfl)
          intro u v h;rw [l u v h]
        exact feedOnly k n i
      apply oneLetter n i 2 _ (fun _ => rfl)
      intro u v h;rw [l u v h]
    exact feedOnly k n i
  apply oneLetter n i 2 _ (fun _ => rfl)
  intro u v h;rw [l u v h]

theorem putOnly (n : Nat) (v : List Port) : Sparse n (fun w => put k w v) := by
  induction v with
  | nil => exact fixed n []
  | cons t v ih =>
    simp only [put,List.flatMap_cons]
    exact (oneOnly k n t).add ih

theorem independent (n : Nat) (i : Int) :
    ∃j : Nat,∀u v : List α,u.length=n → v.length=n → u[j]?=v[j]? → row k u i=row k v i := by
  have h : Sparse n (walk k) :=
    ⟨4*n,fun w t => by rw [walkSize,t],fun j => ⟨j/4,fun u v r s =>
      walkOnly k u v (r.trans s.symm) j⟩⟩
  have q := (((fixed n [delta true]).add h).add (fixed n [latch])).add
    (putOnly k n (ports n k.n))
  obtain ⟨j,g⟩ := q.choose_spec.2 (Weft.owner (width k n) i)
  refine ⟨j,fun u v r s z => ?_⟩
  apply Weft.isolated
  · rw [size,size,r,s]
  rw [size,r,script,script,s,r]
  exact g u v r s z

end Rule30.Copper.Damask
