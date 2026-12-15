import Rule30.CompassBellCrestClimbPair

/-!
A bound from raw input length alone. It covers even the joined
coordinate with the extra unit of initial phase. Higher digit
positions in both lanes are identically zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Dial (Stream Quiet)

theorem writtenSize (qs : List Phase) : (writes qs).length≤3*qs.length := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons q qs ih =>
    have e : ∀ q : Phase,(copies q).length≤3 := by decide
    rw [show writes (q::qs)=copies q++writes qs from rfl,List.length_append,List.length_cons]
    have := e q
    omega

theorem upperSize (w : Word) : (line w).length≤3*w.length := by
  have g := writtenSize (original w)
  rw [original,Uniform.population] at g
  have h : w.count true≤w.length := List.count_le_length
  exact Nat.le_trans g (by omega)

theorem middleSize (xs : List Word) (b : Word) :
    b.length+xs.length≤(interior xs b).length ∧
    (∀ x∈xs,x.length≤(interior xs b).length) := by
  induction xs with
  | nil => simp [interior,signs]
  | cons x xs ih =>
    rw [cons,List.length_append,List.length_cons,closed,List.length_append,signs,
      List.length_map,List.length_cons,List.length_nil]
    refine ⟨by omega,?_⟩
    intro y l
    rcases List.mem_cons.mp l with rfl|e
    · omega
    have := ih.2 y e
    omega

theorem limit (p : Bool) (u : Body) :
    (amounts p u).length≤(tape u).length ∧
      ∀ x∈amounts p u,x.1≤5*(tape u).length+1 ∧ x.2≤5*(tape u).length+1 := by
  cases u with
  | plain w => simp [amounts]
  | series a xs b =>
    have z := middleSize xs b
    have v (w : Word) (c : Bool) : w.count c≤w.length := List.count_le_length
    simp only [amounts,tape,List.length_cons,List.length_map,List.length_append,
      closed,signs,List.length_nil]
    refine ⟨by omega,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · have a1 := v a true
      have a0 := v a false
      have b1 := v b true
      have b0 := v b false
      cases p <;> simp [joint] <;> omega
    obtain ⟨w,l,rfl⟩ := List.mem_map.mp h
    have g := z.2 w l
    have a1 := v w true
    have a0 := v w false
    simp only [plain];omega

theorem recordSize (w : Word) :
    (record w).length≤3*w.length ∧
      ∀ x∈record w,x.1≤15*w.length+1 ∧ x.2≤15*w.length+1 := by
  have h := limit (upper (start w)) (parse (line w))
  rw [parsed] at h
  have g := upperSize w
  refine ⟨Nat.le_trans h.1 g,?_⟩
  intro x m
  have := h.2 _ m
  omega

def depth (w : Word) := (15*w.length+1).log2+1

theorem high (w : Word) {d : Nat} (l : depth w≤d) :
    Quiet (comparisons (record w) d) := by
  have b : 15*w.length+1<2^d :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) l)
  intro z e
  rcases List.mem_cons.mp e with rfl|e
  · rfl
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp e
  have u := (recordSize w).2 _ m
  simp only [digits,Nat.testBit_lt_two_pow (show x.1<2^d by omega),
    Nat.testBit_lt_two_pow (show x.2<2^d by omega)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
