import Rule30.ComplexityAlternating

/-! A finite directed walk can be shortened to a path with no repeated
vertices. This justifies a finite answer for unrestricted reachability. -/
namespace Rule30.Complexity.Uniform.Reach
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option Elab.async false

variable {V : Type} {x y z : V} {l : List V} {g : V × V → Bool}

/-- l lists the vertices visited after the starting vertex, including
the endpoint unless the path has length zero. -/
def Walk (g : V × V → Bool) : V → List V → V → Prop
  | a, [], b => a=b
  | a, c::p, b => g (a,c)=true ∧ Walk g c p b

def Path (g : V × V → Bool) (x z : V) := ∃l, Walk g x l z
def Within (g : V × V → Bool) (n : Nat) (x z : V) := ∃l, Walk g x l z ∧ l.length≤n

theorem suffix (h : Walk g x l z) (u : l.Nodup) (p : y ∈ l) :
    ∃s, Walk g y s z ∧ (y::s).Nodup := by
  induction l generalizing x with
  | nil => simp at p
  | cons b l ih =>
    rw [Walk] at h
    rcases List.mem_cons.mp p with rfl|p
    · exact ⟨_,h.2,u⟩
    exact ih h.2 (List.nodup_cons.mp u).2 p

theorem shorten (h : Walk g x l z) : ∃s, Walk g x s z ∧ (x::s).Nodup := by
  induction l generalizing x with
  | nil => exact ⟨[],h,by simp⟩
  | cons b l ih =>
    rw [Walk] at h
    obtain ⟨s,w,u⟩ := ih h.2
    by_cases p : x ∈ b::s
    · exact suffix (by rw [Walk];exact ⟨h.1,w⟩ : Walk g x (b::s) z) u p
    exact ⟨b::s,by rw [Walk];exact ⟨h.1,w⟩,List.nodup_cons.mpr ⟨p,u⟩⟩

theorem distinct {n : Nat} {u : List (Fin n)} (h : u.Nodup) (pool : List Nat)
    (cover : ∀i∈u,i.val ∈ pool) : u.length≤pool.length := by
  induction u generalizing pool with
  | nil => simp
  | cons a u ih =>
    rw [List.nodup_cons] at h
    have member := cover a (by simp)
    have bound := ih h.2 (pool.erase a.val) (by
      intro i m
      have ne : i.val≠a.val := fun e => h.1 (Fin.ext e ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (cover _ (List.mem_cons_of_mem _ m)))
    rw [List.length_erase_of_mem member] at bound
    have pos : 0<pool.length := List.length_pos_of_mem member
    rw [List.length_cons]
    omega

theorem bounded {n : Nat} {f : Fin n × Fin n → Bool} {a b : Fin n} :
    Path f a b ↔ Within f n a b := by
  constructor
  · rintro ⟨l,w⟩
    obtain ⟨s,t,u⟩ := shorten w
    have j := distinct u (List.range n) (fun i _ => List.mem_range.mpr i.isLt)
    rw [List.length_cons,List.length_range] at j
    exact ⟨s,t,by omega⟩
  rintro ⟨s,t,_⟩
  exact ⟨s,t⟩

theorem join (u v : List V) : Walk g x (u++v) z ↔ ∃b, Walk g x u b ∧ Walk g b v z := by
  induction u generalizing x with
  | nil => simp [Walk]
  | cons a u ih =>
    simp only [List.cons_append,Walk,ih]
    constructor
    · rintro ⟨e,b,p,q⟩
      exact ⟨b,⟨e,p⟩,q⟩
    rintro ⟨b,⟨e,p⟩,q⟩
    exact ⟨e,b,p,q⟩

theorem double (k : Nat) :
    Within g (k*2) x z ↔ ∃b, Within g k x b ∧ Within g k b z := by
  constructor
  · rintro ⟨l,w,h⟩
    have v : Walk g x (l.take k ++ l.drop k) z := by rw [List.take_append_drop];exact w
    obtain ⟨b,p,q⟩ := (join _ _).mp v
    exact ⟨b,⟨_,p,by rw [List.length_take];omega⟩,
      ⟨_,q,by rw [List.length_drop];omega⟩⟩
  rintro ⟨b,⟨l,p,h⟩,⟨m,q,e⟩⟩
  exact ⟨l++m,(join _ _).mpr ⟨b,p,q⟩,by rw [List.length_append];omega⟩

theorem single : Within g 1 x z ↔ x=z ∨ g (x,z)=true := by
  constructor
  · rintro ⟨_|⟨a,_|⟨b,l⟩⟩,w,h⟩
    · exact .inl w
    · simp only [Walk] at w
      rw [←w.2]
      exact .inr w.1
    simp at h
  rintro (e|e)
  · exact ⟨[],e,by simp⟩
  exact ⟨[z],by simp [Walk,e],by simp⟩

end Rule30.Complexity.Uniform.Reach
