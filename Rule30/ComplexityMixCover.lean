import Rule30.ComplexityMixTrial

/-!
There are at most 2^(n*n) directed graphs, including graphs with
loops. Consequently n*n+1 shared trials suffice to protect every
reachable input. An unreachable target always stays dark, for
every possible choice of masks.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}

open Reach (Path Walk)
variable {x z : Fin n} {t : Nat}

def assignments [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _=>false]
  | i::is =>
    let write := fun (v : Bool) (p : α → Bool) (j : α)=>if j=i then v else p j
    (assignments is).map (write false) ++ (assignments is).map (write true)

theorem card [DecidableEq α] (is : List α) : (assignments is).length=2^is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [assignments,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ,
      Nat.mul_two]

theorem allBits [DecidableEq α] (is : List α) (p : α → Bool) :
    ∃q∈assignments is,∀i∈is,q i=p i := by
  induction is with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i is ih =>
    obtain ⟨r,h,e⟩ := ih
    refine ⟨fun j=>if j=i then p i else r j,?_,?_⟩
    · rw [assignments,List.mem_append]
      cases p i
      · exact .inl (List.mem_map.mpr ⟨_,h,rfl⟩)
      exact .inr (List.mem_map.mpr ⟨_,h,rfl⟩)
    intro j u
    dsimp only
    split
    · next h => rw [h]
    next g => exact e j ((List.mem_cons.mp u).resolve_left g)

def pairs (xs : List (Fin n)) : List (Arc n) :=
  xs.flatMap fun i=>(List.finRange n).map fun j=>(i,j)

def graphs (n : Nat) := assignments (pairs (List.finRange n))

theorem size (n : Nat) : (graphs n).length=2^(n*n) := by
  have e (xs : List (Fin n)) : (pairs xs).length=xs.length*n := by
    unfold pairs
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_finRange,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [graphs,card,e,List.length_finRange]

theorem includes (g : Graph n) : g ∈ graphs n := by
  obtain ⟨q,h,u⟩ := allBits (pairs (List.finRange n)) g
  have e : q=g := by
    funext ⟨i,j⟩
    exact u _ (List.mem_flatMap.mpr ⟨i,allFin i,List.mem_map.mpr ⟨j,allFin j,rfl⟩⟩)
  exact e ▸ h

theorem exists_bit (f : α → Bool) (is : List α) (e : parity f is=true) :
    ∃i,f i=true := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    cases a : f i
    · rw [parity,a,Bool.false_xor] at e
      exact ih e
    exact ⟨i,a⟩

theorem sound (g : Graph n) (m : Trial n b) (s : Node n b) (t : Nat)
    (j : Node n b) (h : wave g m s t j=true) : Path g (home s) (home j) := by
  induction t generalizing j with
  | zero =>
    simp only [wave,seed,decide_eq_true_eq] at h
    exact ⟨[],by rw [h,Reach.Walk]⟩
  | succ t ih =>
    rw [wave] at h
    change parity (fun i=>incoming g (wave g m s t) (home j) i && m t (lane j) i)
      (List.finRange (n*b))=true at h
    obtain ⟨i,e⟩ := exists_bit _ _ h
    simp only [incoming,allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
    have u := ih _ e.1.1
    rcases e.1.2 with q|q
    · rwa [←q]
    obtain ⟨l,w⟩ := u
    exact ⟨l++[home j],(Reach.join _ _).mpr ⟨home i,w,by simp [Reach.Walk,q]⟩⟩

theorem cover (r : Fin b) (x z : Fin n) (h : n≤t) (c : 2*t≤2^b) :
    ∃f : Fin (n*n+1) → Trial n b,∀g : Graph n,
      (∃i,test (pack x r) z t (f i) g=true) ↔ Path g x z := by
  classical
  let l := (graphs n).filter (fun g=>decide (Path g x z))
  have p (g : Graph n) : g ∈ l ↔ Path g x z := by
    simp only [l,List.mem_filter,includes,decide_eq_true_eq,true_and]
  obtain ⟨f,e⟩ := many r l (fun g j=>(p g).mp j) h c (n*n+1)
  let check := fun g=>any (fun i=>test (pack x r) z t (f i) g)
  have zero : miss l check=[] := by
    have w : l.length≤2^(n*n) := by rw [←size];exact List.length_filter_le _ _
    apply List.length_eq_zero_iff.mp
    by_cases u : 1≤(miss l check).length
    · have bnd := Nat.le_trans (Nat.mul_le_mul_left _ u) (Nat.le_trans e w)
      rw [Nat.mul_one,Nat.pow_succ] at bnd
      have : 0<(2:Nat)^(n*n) := Nat.pow_pos (by decide)
      omega
    omega
  refine ⟨f,?_⟩
  intro g
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨k,d⟩ := (exists_iff _).mp j
    have a := sound g (f i) (pack x r) t (pack z k) d
    rwa [home_pack,home_pack] at a
  intro u
  apply (exists_iff _).mp
  change check g=true
  cases w : check g
  · have a := failed.mpr (show g ∈ l ∧ check g=false from ⟨(p g).mpr u,w⟩)
    rw [zero] at a;contradiction
  rfl

end Rule30.Complexity.Uniform.Mix
