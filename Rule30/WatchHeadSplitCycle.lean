import Rule30.WatchHeadSplitTransfer

/-!
The exact clock for an unpadded logical instruction. The receiver
takes one unit at a time. At an empty sender both amounts stay fixed
and their roles interchange. After two reversals the lap count grows.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

def State.sum (v : State) := v.x+v.y
def State.next (v : State) := if v.available=0 then v.turn else v.send
def State.lap (v : State) (z : Nat) := if v.available=0 ∧ v.back then z+1 else z
def State.cost (v : State) (k : Nat) := if v.available=0 then size k-v.sum else 1
def State.Valid (v : State) (k : Nat) := 0<v.sum ∧ v.sum<size k
def State.index (v : State) (k z : Nat) := rank k v.available (2*z+v.back.toNat)

def encode (k : Nat) (v : State) (z : Nat) :=
  (source k v.sum).install (v.index k z)

theorem available_le (v : State) : v.available ≤ v.sum := by
  unfold State.available State.sum
  split <;> omega

theorem next_sum (v : State) : v.next.sum = v.sum := by
  cases v with
  | mk x y d =>
    cases d <;> simp [State.next,State.sum,State.available,State.turn,State.send]
    all_goals split <;> simp [State.sum] <;> omega

theorem valid {k : Nat} {v : State} (h : v.Valid k) : v.next.Valid k := by
  rw [State.Valid,next_sum]
  exact h

theorem cost_pos {k : Nat} {v : State} (h : v.Valid k) : 0<v.cost k := by
  unfold State.cost
  have := h.2
  split <;> omega

theorem index_spec {k : Nat} {v : State} (h : v.Valid k) (z : Nat) :
    let n := v.index k z
    low k n=v.available ∧ high k n=2*z+v.back.toNat ∧
    direction k n=v.back ∧ laps k n=z := by
  have a := coordinates k v.available (2*z+v.back.toNat)
    (Nat.lt_of_le_of_lt (available_le v) h.2)
  refine ⟨a.1,a.2,?_,?_⟩
  · dsimp only [direction,State.index]
    rw [a.2]
    cases v.back <;> simp [odd] <;> omega
  · dsimp only [laps,State.index]
    rw [a.2]
    cases v.back <;> simp <;> omega

theorem initial {k : Nat} {v : State} (h : v.Valid k) (z : Nat) :
    state k v.sum (v.index k z)=v := by
  have u := index_spec h z
  rw [state,u.1,u.2.2.1,distribute,Nat.min_eq_right (available_le _)]
  cases v with
  | mk x y d =>
    cases d <;> simp [State.available,State.sum,place] <;> omega

theorem recovered {k : Nat} {v : State} (h : v.Valid k) (z w : Nat) :
    read k (encode k v z)=v ∧ readLaps k w (encode k v z)=z%2^w := by
  rw [encode,read_exact h.2,initial h,lap_count h.2,(index_spec h z).2.2.2]
  exact ⟨rfl,rfl⟩

theorem sensor {k : Nat} {v : State} (h : v.Valid k) (z : Nat) :
    let e := source k v.sum
    let x := encode k v z
    (flag e k x ↔ v.available=0) ∧
    (Reaches x e.site (e.distance (k+1)) ↔ v.available=0 ∧ v.back=true) := by
  dsimp only [encode]
  rw [flag_iff,deep,(index_spec h z).1,(index_spec h z).2.2.1]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem index_step {k : Nat} {v : State} (h : v.Valid k) (z : Nat) :
    v.index k z + v.cost k = v.next.index k (v.lap z) := by
  have b := available_le v
  have d := h.2
  have p := h.1
  by_cases a : v.available=0
  · have f : v.turn.available = v.sum := by
      cases v with
      | mk x y r =>
        cases r <;> simp [State.available,State.turn,State.sum] at a ⊢ <;> omega
    have g : 2*v.lap z + v.turn.back.toNat = 2*z+v.back.toNat+1 := by
      rw [State.lap,State.turn]
      cases v.back <;> simp [a] <;> omega
    rw [State.cost,State.next,if_pos a,if_pos a,State.index,State.index,
      a,f,g,rank,rank,Nat.mul_succ]
    omega
  have f : v.send.available=v.available-1 ∧ v.send.back=v.back := by
    cases v with
    | mk x y r => cases r <;> exact ⟨rfl,rfl⟩
  rw [State.cost,State.next,if_neg a,if_neg a,State.index,State.index,
    f.1,f.2,State.lap,if_neg (by simp [a]),rank,rank]
  omega

/-- The complete row after one instruction is the prescribed encoding
of both balances, direction and next lap. -/
theorem execute {k : Nat} {v : State} (h : v.Valid k) (z : Nat) :
    frame (encode k v z) ((source k v.sum).period * v.cost k) =
      encode k v.next (v.lap z) := by
  rw [encode,encode,Train.forever,index_step h,next_sum]

end Rule30.HeadSplit
