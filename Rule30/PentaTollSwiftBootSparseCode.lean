import Rule30.PentaTollSwiftBootSparseCone

/-! A code for B edits in C chunks of 2^L positions.
Each marker costs L+1 bits and each chunk costs one bit.
The decoder can ignore the order and repetitions of the edits. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Capacity
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def decode (l : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,z =>
    if z%2=1 then z/2%2^l :: decode l k (z/2/2^l)
    else (decode l k (z/2)).map (fun i=>i+2^l)

theorem blank (l k : Nat) : decode l k 0=[] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decode,ih]

theorem marker (l k i z : Nat) (h : i<2^l) :
    decode l (k+1) (2*(2^l*z+i)+1)=i::decode l k z := by
  have p : 0<2^l := Nat.pow_pos (by decide)
  rw [decode,if_pos (by omega),show (2*(2^l*z+i)+1)/2=2^l*z+i by omega,
    Nat.mul_add_div p,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.add_comm (2^l*z) i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem chunk (l k z : Nat) :
    decode l (k+1) (2*z)=(decode l k z).map (fun i=>i+2^l) := by
  rw [decode,if_neg (by omega),show 2*z/2=z by omega]

theorem fits {i z u l : Nat} (a : i<2^l) (b : z<2^u) :
    2*(2^l*z+i)+1<2^(u+(l+1)) := by
  have t := Nat.mul_le_mul_left (2^l) (show z+1≤2^u by omega)
  rw [Nat.mul_succ] at t
  rw [Nat.pow_add,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (2^u) (2^l)]
  omega

theorem encode (l k b c : Nat) (e : k=b+c) (s : List Nat) (a : s.length≤b)
    (r : ∀i,i∈s → i<2^l*c) :
    ∃z,z<2^((l+1)*b+c) ∧ ∀i,i∈s ↔ i∈decode l k z := by
  induction k generalizing b c s with
  | zero =>
    have h : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨0,Nat.pow_pos (by decide),by rw [h,blank];simp⟩
  | succ k ih =>
    by_cases t : ∃i,i∈s ∧ i<2^l
    · obtain ⟨i,h,m⟩ := t
      have := List.length_pos_of_mem h
      cases b with
      | zero => omega
      | succ b =>
        obtain ⟨z,g,f⟩ := ih b c (by omega) (s.erase i)
          (by rw [List.length_erase_of_mem h];omega) (fun j u=>r _ (List.mem_of_mem_erase u))
        refine ⟨2*(2^l*z+i)+1,?_,?_⟩
        · rw [Nat.mul_succ,show (l+1)*b+(l+1)+c=(l+1)*b+c+(l+1) by omega]
          exact fits m g
        intro j
        rw [marker _ _ _ _ m,List.mem_cons,←f]
        by_cases u : j=i
        · subst j;simp [h]
        rw [List.mem_erase_of_ne u]
        simp [u]
    cases c with
    | zero =>
      have h : s=[] := by
        cases s with
        | nil => rfl
        | cons i s => have := r i (.head _);simp at this
      exact ⟨0,Nat.pow_pos (by decide),by rw [h,blank];simp⟩
    | succ c =>
      have far : ∀i,i∈s → 2^l≤i := fun i h=>Nat.le_of_not_lt (fun m=>t ⟨i,h,m⟩)
      obtain ⟨z,g,f⟩ := ih b c (by omega) (s.map (fun i=>i-2^l))
        (by simpa using a) (by
          intro j h
          obtain ⟨i,v,rfl⟩ := List.mem_map.mp h
          have u := r i v
          rw [Nat.mul_succ] at u
          have := far i v
          omega)
      refine ⟨2*z,?_,?_⟩
      · rw [←Nat.add_assoc,Nat.pow_succ];omega
      intro j
      rw [chunk,List.mem_map]
      constructor
      · intro h
        have := far j h
        exact ⟨j-2^l,(f _).mp (List.mem_map.mpr ⟨j,h,rfl⟩),by omega⟩
      rintro ⟨i,u,rfl⟩
      obtain ⟨m,v,rfl⟩ := List.mem_map.mp ((f _).mpr u)
      rwa [Nat.sub_add_cancel (far _ v)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Capacity
