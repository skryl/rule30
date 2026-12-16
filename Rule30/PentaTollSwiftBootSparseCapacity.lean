import Rule30.PentaTollSwiftBootSparseCode

/-! A finite test independent of the background and the dynamics.
If a d-bit signal depends only on membership below 2^L C, varying
at most B positions cannot achieve all words for d>(L+1)B+C. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Capacity
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def code (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2*code f n+(f n).toNat

theorem same (f g : Nat → Bool) (d : Nat) (h : ∀i,i<d → f i=g i) :
    code f d=code g d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [code,code,h d (by omega),ih (fun _ l=>h _ (by omega))]

theorem spell (d z : Nat) (l : z<2^d) : ∃f,code f d=z := by
  induction d generalizing z with
  | zero => exact ⟨fun _=>false,by simp at l;rw [l];rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at l
    obtain ⟨f,u⟩ := ih (z/2) (by omega)
    let g := fun i=>if i=d then decide (z%2=1) else f i
    have t : code g d=code f d := same g f d (fun i e=>if_neg (by omega))
    refine ⟨g,?_⟩
    rw [code,t,u,show g d=decide (z%2=1) from if_pos rfl]
    by_cases h : z%2=1
    · rw [decide_eq_true h,Bool.toNat_true];omega
    rw [decide_eq_false h,Bool.toNat_false];omega

theorem cover (s : List Nat) (n : Nat) (h : ∀i,i<n → i∈s) : n≤s.length := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have t := h n (by omega)
    have u := ih (s.erase n) (fun i l=>(List.mem_erase_of_ne (by omega)).mpr (h _ (by omega)))
    rw [List.length_erase_of_mem t] at u
    have := List.length_pos_of_mem t
    omega

def Local (f : List Nat → Nat → Bool) (r d : Nat) :=
  ∀s t,(∀i,i<r → (i∈s ↔ i∈t)) → ∀j,j<d → f s j=f t j

def Missing (f : List Nat → Nat → Bool) (b d : Nat) :=
  ∃g : Nat → Bool,∀s : List Nat,s.length≤b → ∃i,i<d ∧ f s i≠g i

theorem low (f : List Nat → Nat → Bool) (l b c d : Nat)
    (h : Local f (2^l*c) d) (e : (l+1)*b+c<d) : Missing f b d := by
  let report := fun z=>code (f (decode l (b+c) z)) d
  let table := (List.range (2^((l+1)*b+c))).map report
  have z : ∃i,i<2^d ∧ i∉table := by
    apply Classical.byContradiction
    intro bad
    have t := cover table (2^d) (fun i u=>Classical.byContradiction (fun g=>bad ⟨i,u,g⟩))
    rw [show table=(List.range (2^((l+1)*b+c))).map report from rfl,
      List.length_map,List.length_range] at t
    have g := Nat.pow_le_pow_right (show 0<2 by decide) e
    change 2^((l+1)*b+c+1)≤2^d at g
    rw [Nat.pow_succ] at g
    have z : 0<2^((l+1)*b+c) := Nat.pow_pos (by decide)
    omega
  obtain ⟨m,u,w⟩ := z
  obtain ⟨g,t⟩ := spell d m u
  refine ⟨g,?_⟩
  intro s a
  let s' := s.filter (fun i=>decide (i<2^l*c))
  obtain ⟨j,v,o⟩ := encode l (b+c) b c rfl s'
    (Nat.le_trans (List.length_filter_le _ _) a)
    (fun i l=>of_decide_eq_true (List.mem_filter.mp l).2)
  have eq : ∀i,i<2^l*c → (i∈s ↔ i∈decode l (b+c) j) := by
    intro i z
    rw [←o]
    simp [s',z]
  apply Classical.byContradiction
  intro fail
  apply w
  refine List.mem_map.mpr ⟨j,List.mem_range.mpr v,?_⟩
  exact (same _ _ d (h s _ eq)).symm.trans
    ((same _ g d (fun i l=>Classical.byContradiction (fun r=>fail ⟨i,l,r⟩))).trans t)

theorem none (f : List Nat → Nat → Bool) : Missing f 0 1 := by
  refine ⟨fun i=>!(f [] i),?_⟩
  intro s l
  rw [List.eq_nil_of_length_eq_zero (show s.length=0 by omega)]
  exact ⟨0,by decide,by change f [] 0≠!(f [] 0);cases f [] 0 <;> decide⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Capacity
