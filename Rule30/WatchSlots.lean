import Rule30.WatchBatch

/-!
Prepare two independent computed bits on a common orbit. The
first slot is XOR(a,b), the second is NOT a. The four possible
pairs have a shared 616-bit interface to their later consumers.
-/
namespace Rule30.Watched.Control.Store.Replay.Dual

def seed : Nat := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def routeX (a b : Bool) := [3,3]++train (Recall.ops a b) (route 6)

def setup (a b : Bool) := 5085::routeX a b

def origin (a b : Bool) (w : Nat) := out (routeX a b) (act 5085 (w <<< 1))

def reference : Bool → Bool → Nat
  | false,false => 0xaaaaaaaaaaaaaaaaaaaaaaaaa88103d56ec9ddc80f5581a19e0e813ccb3bd1ceb622d03eac69639649bd3a098da250c4eb9b69ec855dbd9b4e412467f807c124c1840919fb99bf315a1a06e8a4
  | false,true => 0xaaaaaaaaaaaaaaaaaaaaaaaaa8813d019831cd495fdec483203aca7e95430115063ab1b489a709f1f1bc787753233a53ae3533dfd492e0def3df62c3d6ef50b9ace9d341c442054ccf080f4ea4
  | true,false => 0xaaaaaaaaaaaaaaaaaaaaaaaaa88103d56ec9ddc80f5581a19e0e82653c7f2c9699c55918e5a7620bf0f0b80fe602363da0517d7810675f21cdebcfb56b84c95bcbf3bffae194a1536297afc06a
  | true,true => 0xaaaaaaaaaaaaaaaaaaaaaaaaa8813d019831cd495fdec483203ac88ee332092e0b918d69fd0bd358d6443409e2b1c7d7d5cb1d92c712a93447c09ee2b2a1b5de413b1c12bc9a01ef4e4e31b66a

def Pair (w : Nat) (q r : Bool) := Match (w <<< 1) (reference q r) 616

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem seed_match (w : Nat) : Match (act 5085 (w <<< 1)) seed 1130 := by
  have z : ∀ i : Fin 1130, seed.testBit i.val=decide (i.val%2=1) := by decide +kernel
  intro i hi
  exact (alternating (tick false (w <<< 1)) 565 i hi).trans (z ⟨i,hi⟩).symm

theorem route_cost (a b : Bool) : (plan (routeX a b)).length=514 := by
  rw [routeX,charge,duration,cost_route,
    show (Recall.ops a b).length=3 by rfl,show (plan [3,3]).length=8 by decide]

theorem setup_cost (a b : Bool) : (plan (setup a b)).length=5600 := by
  rw [setup,cost,route_cost]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem base_cases : ∀ a b : Bool,
    legal (routeX a b) seed=true ∧
    fits (feed (plan (routeX a b)) seed) (a ^^ b)=true ∧
    feed (plan (routeX a b)) seed%2^616=reference (a ^^ b) (!a) := by decide +kernel

theorem prepare (a b : Bool) (cs : List Nat) (w : Nat) :
    Pair (origin a b w) (a ^^ b) (!a) ∧
    Gap (input (setup a b++cs) w) 5600 (input cs (origin a b w)) := by
  have m : Match (act 5085 (w <<< 1)) seed (616+(plan (routeX a b)).length) := by
    rw [route_cost]
    exact seed_match w
  obtain ⟨i,j,k⟩ := base_cases a b
  obtain ⟨_,t,f,_⟩ := Replay.restore (routeX a b) cs (by decide) m i j
  rw [route_cost] at t
  refine ⟨?_,?_⟩
  · intro s hs
    exact (f s hs).trans (Match.same (n:=616) k s hs)
  exact (jump (5085::(routeX a b++cs)) (w <<< 1) (by simp [Nat.testBit_shiftLeft])).trans t

theorem slot_table : ∀ q r : Bool,
    fits (reference q r) q=true ∧ (reference q r).testBit 9=r := by decide +kernel

variable {w : Nat} {q r : Bool}

theorem Pair.live (h : Pair w q r) : Held w q := by
  have t := (sound (x:=w <<< 1) (fun i hi => h i (by omega)) (slot_table q r).1).2
  rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by decide)] at t
  exact t

theorem Pair.bits (h : Pair w q r) (cs : List Nat) : input cs w 2=q ∧ input cs w 10=r := by
  refine ⟨stored _ h.live,?_⟩
  have a := (h 9 (by decide)).trans (slot_table q r).2
  exact (operand _ _ 8).trans (by simpa [Nat.testBit_shiftLeft] using a)

theorem reachable (q r : Bool) (w : Nat) (cs : List Nat) :
    ∃ a b : Bool, Pair (origin a b w) q r ∧
      Gap (input (setup a b++cs) w) 5600 (input cs (origin a b w)) := by
  refine ⟨!r,(!r ^^ q),?_⟩
  simpa using prepare (!r) (!r ^^ q) cs w

end Rule30.Watched.Control.Store.Replay.Dual
