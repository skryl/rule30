import Rule30.PentaTwinProgram

/-! Forgetting blank cells commutes with each scan, even after the
control flow has reentered the same program label arbitrarily often. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program)
open Symbol Packet
variable {Q : Type} {p : Program Q} {i : Code Q} {b q t : Bool}

theorem stems.append (i : Code Q) (b : Bool) (u v : Lane) :
    stems i b (u++v) = stems i b u ++ stems i b v := List.map_append

theorem seeds.append (i : Code Q) (b : Bool) (u v : List Packet) :
    seeds i b (u++v) = seeds i b u ++ seeds i b v := List.map_append

theorem lift {u : Lane} {w : List Cell}
    (h : Scan (raw (inst p i) b) (!b) q (erase u) t w) :
    ∃ v : List Packet, v.length = 2*u.length ∧ erase (unpack b v) = w ∧
      Scan (controller p) (!b) q (stems i b u) t (seeds i b v) := by
  induction u generalizing q w with
  | nil =>
    change Scan _ _ _ [] _ _ at h
    cases h
    exact ⟨[],rfl,rfl,.nil _⟩
  | cons c u ih =>
    cases c with
    | none =>
      change Scan _ _ _ (erase u) _ _ at h
      obtain ⟨v,a,d,e⟩ := ih h
      refine ⟨put [] ++ v,?_,?_,?_⟩
      · rw [List.length_append,put_length,a,List.length_cons,Nat.mul_succ,Nat.add_comm]
      · rw [unpack.append,erase.append,d]
        exact List.nil_append _
      rw [seeds.append]
      exact .cons (a:=stem i b none) rfl rfl rfl e
    | some c =>
      change Scan _ _ _ (c::erase u) _ _ at h
      cases h with
      | cons _ _ hv rest =>
        obtain ⟨v,a,d,e⟩ := ih rest
        let w := (flow (inst p i) b c).output q
        refine ⟨put w ++ v,?_,?_,?_⟩
        · rw [List.length_append,put_length,a,List.length_cons,Nat.mul_succ,Nat.add_comm]
        · rw [unpack.append,erase.append,d]
          have f : erase (unpack b (put w)) = w := packed q b _ c
          rw [f]
          rfl
        rw [seeds.append]
        exact .cons (a:=stem i b (some c)) rfl rfl hv e

theorem release (p : Program Q) (i : Code Q) (b q : Bool) (v : List Packet) :
    Scan (controller p) b q (seeds i b v) q (stems (dest p i q) b (unpack b v)) := by
  induction v with
  | nil => exact .nil _
  | cons a v ih =>
    rw [unpack,List.flatMap_cons,stems.append]
    exact .cons (a:=seed i b a) rfl rfl rfl ih

end Rule30.Penta.Twin
