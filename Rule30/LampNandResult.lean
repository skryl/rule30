import Rule30.LampNandCause
import Rule30.LampNandPulse

/-!
On one autonomous orbit, each transfer value is detected repeatedly
as the finite word grows. Arbitrary right tails cannot suppress either
signal. A compulsory detector cannot separate loops from halts.
-/
namespace Rule30.Quick.LampNand
open Plan.Packed
set_option Elab.async false

variable {x : Nat}

/-- Both transfer values occur, complete with their physical paths. -/
theorem recurringRelay (h : Ready x) (b : Bool) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n+bound b ∧ Relay b (run (row x) (8*i)) ∧
      (signal b).fires (run (row x) (8*i+delay b)) := by
  obtain ⟨i,l,r,d⟩ := recurring b h n
  refine ⟨i,l,r,?_,(reports h b _).mpr ⟨i,rfl,d⟩⟩
  rw [h.round]
  exact relay (h.stable i) d

/-- Every start admits a future pair of opposite data values.
The second transfer changes the enabled register from one to zero. -/
theorem changed (h : Ready x) (n : Nat) :
    ∃ i j, n ≤ i ∧ i < j ∧ j ≤ n+295 ∧
      Relay true (run (row x) (8*i)) ∧ Relay false (run (row x) (8*j)) ∧
      run (row x) (8*j) 1 = true ∧ run (row x) (8*(j+1)) 1 = false := by
  obtain ⟨i,l,r,p,_⟩ := recurringRelay h true n
  obtain ⟨j,a,c,q,z⟩ := recurringRelay h false (i+1)
  have good : done (word x j) := by
    have e := (h.readout (8*j+7)).mp z
    rw [show (8*j+7)/8=j by omega] at e
    exact e.2
  have en : enable (word x j) = true := (Bool.and_eq_true _ _).mp good |>.1
  have u : run (run (row x) (8*j)) 8 1 = false := q.2.1.2.2.1.trans q.1
  rw [←run_add,←Nat.mul_succ] at u
  change i ≤ n+144 at r
  change j ≤ i+1+150 at c
  exact ⟨i,j,l,a,by omega,p,q,by rw [h.round];exact en,u⟩

/-- The starting tick may be inside a round. -/
theorem window (h : Ready x) (b : Bool) (t : Nat) :
    ∃ u, t ≤ u ∧ u < t+8*(bound b+1) ∧ (signal b).fires (run (row x) u) := by
  cases b
  · obtain ⟨i,l,r,_,d⟩ := recurringRelay h false (t/8)
    exact ⟨8*i+7,by omega,by omega,d⟩
  obtain ⟨i,l,r,_,d⟩ := recurringRelay h true ((t+7)/8)
  exact ⟨8*i,by omega,by omega,d⟩

theorem neverSilent (w : List Bool) (b : Bool) (t : Nat) :
    ∃ u, t ≤ u ∧ u < t+8*(bound b+1) ∧ (signal b).fires (run (code.row w) u) := by
  rw [encoded]
  exact window (ready w) b t

/-- At every such transfer the end of the stored word has advanced
eight cells per round. No write or timing input is supplied. -/
theorem growing (w : List Bool) (b : Bool) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n+bound b ∧
      let u := run (code.row (w++[true])) (8*i)
      Relay b u ∧ (signal b).fires (run u (delay b)) ∧
      u (3+↑(w.length+8*i))=true ∧ ∀ j>w.length+8*i, u (3+↑j)=false := by
  obtain ⟨i,l,r,p,d⟩ := recurringRelay (ready (w++[true])) b n
  rw [←encoded,run_add] at d
  rw [←encoded] at p
  exact ⟨i,l,r,p,d,high w i⟩

/-- The usual left clock and the three-cell readiness condition,
with no restriction on cells east of site three. -/
def Installed (u : Row) :=
  (∀ j ≤ (0:Int), u j = wall 0 (-j).toNat) ∧ u 2 = u 1 ∧ (u 1=false → u 3=false)

private theorem approx {u : Row} (h : Installed u) (m : Nat) :
    ∃ y : Nat, Ready y ∧ ∀ j ≤ (m:Int), row y j = u j := by
  let y := pack (fun i => u (1+↑i)) (m+3)
  have rightward (i : Nat) (l : i<m+3) : y.testBit i = u (1+↑i) := by
    simp [y,pack_bit,l]
  refine ⟨y,?_,?_⟩
  · unfold Ready
    rw [rightward 0 (by omega),rightward 1 (by omega),rightward 2 (by omega)]
    exact h.2
  intro j hj
  by_cases neg : j ≤ 0
  · rw [row,left _ _ neg,h.1 _ neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [row,right,rightward _ (by omega)]

private theorem cone {u v : Row} {m : Int} (h : ∀ j ≤ m, u j = v j) (t : Nat)
    (j : Int) (hj : j+t ≤ m) : run u t j = run v t j := by
  induction t generalizing j with
  | zero => exact h j (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- The obstruction holds even for a nonperiodic infinite eastern word. -/
theorem allTails {u : Row} (h : Installed u) (b : Bool) (t : Nat) :
    ∃ r, t ≤ r ∧ r < t+8*(bound b+1) ∧ (signal b).fires (run u r) := by
  obtain ⟨y,p,a⟩ := approx h (t+8*(bound b+1)+4)
  obtain ⟨r,l,c,d⟩ := window p b t
  refine ⟨r,l,c,?_⟩
  intro j
  have small : (signal b).start + j.val ≤ (4:Int) := by
    have e := j.isLt
    cases b
    · change _ < 3 at e
      change 0+↑j.val ≤ (4:Int)
      omega
    change _ < 4 at e
    change 1+↑j.val ≤ (4:Int)
    omega
  exact (cone a r _ (by omega)).symm.trans (d j)

theorem obstruction {A : Type} {source : A → Prop} {encode : A → Row}
    (h : ∀ a, Installed (encode a)) (b : Bool)
    (correct : ∀ a, source a ↔ (signal b).eventually (encode a)) :
    ∀ a, source a := by
  intro a
  obtain ⟨r,_,_,d⟩ := allTails (h a) b 0
  exact (correct a).mpr ⟨r,d⟩

end Rule30.Quick.LampNand
