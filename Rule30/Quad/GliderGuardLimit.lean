import Rule30.Quad.GliderGuardRead

/-! On a run of n increments followed by m decrements the line fires
exactly for n<m. The first high sample can be arbitrarily late. -/
namespace Rule30.Quad.Glider.Guard
open List (replicate)

def word (n m : Nat) : Program := replicate n .inc ++ replicate m .dec

theorem instruction (n m i : Nat) :
    opcode (word n m) i=if i<n then .inc else if i<n+m then .dec else .idle := by
  rw [opcode,word]
  by_cases a : i<n
  · rw [List.getElem?_append_left (by simpa using a),List.getElem?_replicate,if_pos a,if_pos a]
    rfl
  rw [List.getElem?_append_right (by simp;omega),List.length_replicate,
    List.getElem?_replicate,if_neg a]
  by_cases b : i<n+m
  · rw [if_pos b,if_pos (by omega)];rfl
  rw [if_neg b,if_neg (by omega)];rfl

theorem account (n m i : Nat) :
    balance (word n m) i =
      if i<n then (i:Int) else if i<n+m then 2*↑n-↑i else ↑n-↑m := by
  induction i with
  | zero => rw [initial];split <;> first | omega | split <;> omega
  | succ i h =>
    rw [advance,h,instruction]
    split <;> (try split) <;> (try split) <;> (try split) <;> simp [Op.delta] <;> omega

theorem boundary (n m i : Nat) : request (word n m) i ↔ n<m ∧ i=2*n := by
  rw [request,account,instruction]
  split
  · simp [Op.check];omega
  split <;> simp [Op.check] <;> omega

theorem compare (n m : Nat) : alarm (seed (word n m)) ↔ n<m := by
  rw [detects]
  constructor
  · rintro ⟨i,h⟩
    exact ((boundary _ _ _).mp h).1
  intro h
  exact ⟨2*n,(boundary _ _ _).mpr ⟨h,rfl⟩⟩

theorem deadline (n m : Nat) (e : n<m) :
    (∀ i<2*n,pulse (seed (word n m)) i=false) ∧ pulse (seed (word n m)) (2*n)=true := by
  apply (first_hit _ _).mpr
  exact ⟨fun i h a => by rw [boundary] at a;omega,(boundary _ _ _).mpr ⟨e,rfl⟩⟩

theorem unbounded (t : Nat) :
    ∃ w : Program,alarm (seed w) ∧ ∀ n,tick n≤t → pulse (seed w) n=false := by
  refine ⟨word t (t+1),(compare _ _).mpr (by omega),?_⟩
  exact fun n h => (deadline t (t+1) (by omega)).1 n (by unfold tick at h;omega)

end Rule30.Quad.Glider.Guard
