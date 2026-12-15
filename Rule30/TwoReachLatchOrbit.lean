import Rule30.TwoReachLatchPath

/-!
Halting of any finite two-counter table is exactly the first high
along a single fixed progression of raw sites on the prepared orbit.
No halt can occur between tests and be missed. The clock and site
formula do not inspect the source, the layout or the current row.
The left input is computable on demand and is generally infinite.
-/
namespace Rule30.Two.Reach.Fast.Stream
open Ray (Table Label State)
open Paths (Path)
open Feedback.Five.Latch
variable {m : Nat}

def schedule (p : Table m) (s : State m) := series s.pc (Paths.read p s.x s.y)
def row (p : Table m) (s : State m) := (schedule p s).initial
def address (i : Nat) : Int := 2-12*i
def high (x : Row) (i : Nat) := run x (26*i) (address i)=true
def count (q : Label m) (h : Nat) := (layout q h).length
def limit (m h : Nat) := (2*(m+1)+5)*Pool.cap m h+(h+1)

private theorem cost_path {q : Label m} {w : Path m} {h : Nat} (g : w ∈ First.batch q h) :
    (path q w).length≤2*(m+1)+5 := by
  have b := Pool.clause_size true (First.member g).2.1
  rw [form,List.length_append] at b
  change (front true q w).length+1=2*(m+1)+5 at b
  rw [path,List.length_append,List.length_map]
  exact Nat.le_trans (Nat.add_le_add_right (List.length_filter_le _ _) 1) (Nat.le_of_eq b)

private theorem cost_batch (q : Label m) (h : Nat) :
    (stages q h).length≤(2*(m+1)+5)*(First.batch q h).length+1 := by
  have bound (u : List (Path m)) (l : ∀ w ∈ u, w ∈ First.batch q h) :
      (u.flatMap (path q)).length≤(2*(m+1)+5)*u.length := by
    induction u with
    | nil => simp
    | cons w u ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (ih (fun a e => l a (List.mem_cons_of_mem _ e)))
        (cost_path (l _ List.mem_cons_self))
  rw [stages,List.length_append]
  exact Nat.add_le_add_right (bound _ (fun _ z => z)) 1

theorem quadratic (q : Label m) (h : Nat) : count q h≤limit m h := by
  have b : count q h≤(2*(m+1)+5)*(First.through q h).length+(h+1) := by
    unfold count
    induction h with
    | zero => exact cost_batch q 0
    | succ h ih =>
      have p := cost_batch q (h+1)
      rw [layout,List.length_append,First.through,List.length_append,Nat.mul_add]
      omega
  exact Nat.le_trans b
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (First.quadratic _ _)) _)

theorem command (p : Table m) (s : State m) (i : Nat) :
    run (row p s) (26*i) (-12*i-1)=((schedule p s).input i).bit :=
  (schedule p s).command i

theorem stage (p : Table m) (s : State m) (h : Nat) :
    high (row p s) (count s.pc h) ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  have e := (schedule p s).last h
  have l : ((schedule p s).word h).length=count s.pc h := by simp only [schedule,series,count,List.length_map]
  rw [l,Series.signal] at e
  change (schedule p s).observed (count s.pc h)=(Feedback.Five.packet (act p s (layout s.pc h) 4)).testBit 2 at e
  rw [endState,(raw _ _).1] at e
  change (schedule p s).observed (count s.pc h)=true ↔ _
  rw [e,First.through_eval]

theorem holds (p : Table m) (s : State m) {i j : Nat} (l : i≤j)
    (g : high (row p s) i) : high (row p s) j :=
  (schedule p s).sticky l g

theorem halts (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ i, high (row p s) i := by
  constructor
  · rintro ⟨t,g⟩
    exact ⟨_,(stage p s t).mpr ⟨t,by omega,g⟩⟩
  rintro ⟨i,g⟩
  obtain ⟨j,_,e⟩ := (stage p s i).mp (holds _ _ (Nat.le_of_lt (grows _ _)) g)
  exact ⟨j,e⟩

theorem permanent (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ i, ∀ j, i≤j → high (row p s) j := by
  rw [halts]
  exact ⟨fun ⟨i,g⟩ => ⟨i,fun _ l => holds _ _ l g⟩,fun ⟨i,g⟩ => ⟨i,g _ (Nat.le_refl _)⟩⟩

theorem latency (p : Table m) (s : State m) (h : Nat) (g : stopped p (iterateSource (step p) s h)) :
    ∀ i, limit m h≤i → high (row p s) i := fun _ l =>
  holds p s (Nat.le_trans (quadratic s.pc h) l) ((stage p s h).mpr ⟨h,Nat.le_refl _,g⟩)

end Rule30.Two.Reach.Fast.Stream
