import Rule30.SelectorProjection
import Rule30.HiddenTileFirCore
import Rule30.Locality

/-!
Synchronous functional completeness on the line. A single finite seed
of constants and unnegated projections realizes a specified list of
truth tables in order on one output row. Projection symbols may
repeat. In particular the seed need not be simple in the sense of
Castronuovo, Dennunzio and Margara.
-/
namespace Rule30.Selector
open HiddenTile.Fir (view view_run)

variable {k : Nat}

def pitch (k : Nat) := 2*time k+1

def strip : List (Table k) → Address k → Row
  | [],_,_ => false
  | f::l,z,i =>
    if i<0 then false else if i<↑(pitch k) then initial f z (i-↑(boundary k))
    else strip l z (i-↑(pitch k))

theorem alphabet (l : List (Table k)) (i : Int) :
    Pulse.Five.Simple (fun z => strip l z i) := by
  induction l generalizing i with
  | nil => exact Or.inl ⟨false,fun _ => rfl⟩
  | cons f l ih =>
    simp only [strip]
    by_cases a : i<0
    · simp only [if_pos a];exact Or.inl ⟨false,fun _ => rfl⟩
    simp only [if_neg a]
    by_cases b : i<↑(pitch k)
    · simp only [if_pos b]
      exact projection _ _
    simp only [if_neg b]
    exact ih _

theorem extent (l : List (Table k)) (z : Address k) (i : Int)
    (e : i<0 ∨ ↑(pitch k*l.length)≤i) : strip l z i=false := by
  induction l generalizing i with
  | nil => rfl
  | cons f l ih =>
    rw [List.length_cons,Nat.mul_succ] at e
    rw [strip]
    split
    · rfl
    rw [if_neg (by omega)]
    exact ih _ (by omega)

def site (k j : Nat) : Int := ↑(pitch k*j)+↑(time k)

theorem on_strip (l : List (Table k)) (z : Address k) (j : Nat) (f : Table k)
    (e : l[j]?=some f) :
    run (strip l z) (time k) (site k j)=f z := by
  induction l generalizing j with
  | nil => simp at e
  | cons g l ih =>
    cases j with
    | zero =>
      have a : g=f := Option.some.inj e
      subst g
      rw [site,Nat.mul_zero,Int.natCast_zero,Int.zero_add]
      have fixed : run (view (initial f z) (-↑(boundary k))) (time k) (↑(time k))=f z := by
        rw [view_run,view,Int.add_comm]
        exact physical f z
      refine Eq.trans (light_cone ?_) fixed
      intro i h r
      rw [strip,if_neg (by omega),if_pos (by unfold pitch;omega),view]
      congr 1
      omega
    | succ j =>
      have v : run (view (strip (g::l) z) (↑(pitch k))) (time k) (site k j) =
          run (strip l z) (time k) (site k j) := by
        apply light_cone
        intro i h r
        unfold site at h
        rw [view,strip,if_neg (by omega),if_neg (by omega),show (↑(pitch k):Int)+i-↑(pitch k)=i by omega]
      rw [view_run,view] at v
      rw [show site k (j+1)=↑(pitch k)+site k j by unfold site;rw [Nat.mul_succ];omega,v]
      exact ih j e

def overwrite (a : Address k) (b : Bool) (f : Table k) : Table k := fun z =>
  if List.ofFn z=List.ofFn a then b else f z

theorem override (a z : Address k) (b : Bool) (f : Table k) (e : z≠a) :
    overwrite a b f z=f z := by
  rw [overwrite,if_neg]
  intro h
  apply e
  funext j
  have q := congrArg (fun w : List Bool => w[j.val]?) h
  simpa [j.isLt] using q

def variants : List (Address k) → List (Table k)
  | [] => [fun _ => false]
  | a::l =>
    let u := variants l
    u.map (overwrite a false) ++ u.map (overwrite a true)

theorem length (l : List (Address k)) : (variants l).length=2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [variants,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem covers (f : Table k) (l : List (Address k)) :
    ∃ g ∈ variants l, ∀a∈l,g a=f a := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a l ih =>
    obtain ⟨g,h,e⟩ := ih
    refine ⟨overwrite a (f a) g,?_,?_⟩
    · rw [variants,List.mem_append]
      cases f a
      · exact Or.inl (List.mem_map_of_mem h)
      exact Or.inr (List.mem_map_of_mem h)
    intro z hz
    by_cases b : z=a
    · subst z;simp [overwrite]
    rw [override _ _ _ _ b]
    exact e _ ((List.mem_cons.mp hz).resolve_left b)

def tables (k : Nat) := variants (addresses k)

theorem population (k : Nat) : (tables k).length=2^(2^k) := by rw [tables,length,size]

theorem includes (f : Table k) : f ∈ tables k := by
  obtain ⟨g,h,e⟩ := covers f (addresses k)
  have q : g=f := funext (fun a => e a (present a))
  exact q ▸ h

theorem synchronous (k : Nat) :
    ∃P : Address k → Row, (∀i, Pulse.Five.Simple (fun z => P z i)) ∧
      (∀z i, i<0 ∨ ↑(pitch k*2^(2^k):Nat)≤i → P z i=false) ∧
      ∀f : Table k, ∃j<2^(2^k), ∀z, run (P z) (time k) (site k j)=f z := by
  refine ⟨strip (tables k),alphabet _,?_,?_⟩
  · intro z i h
    apply extent
    rwa [population]
  intro f
  obtain ⟨j,h,e⟩ := List.mem_iff_getElem.mp (includes f)
  refine ⟨j,by rwa [population] at h,?_⟩
  exact fun z => on_strip _ z j f (List.getElem?_eq_some_iff.mpr ⟨h,e⟩)

end Rule30.Selector
