import Rule30.Quad.CommandRecallData

/-!
Every gate before the return reads one from site 7. On the return
the stored bit reaches site 7, the actual output and the next enable.
-/
namespace Rule30.Quad.Command.Recall
open Compact (Suffix)
open Lag (traceBits traceStep)

def Seen (x : Row) (k : Nat) (b : Bool) :=
  (∀ i<k, prior x i=true ∧ data x i=true ∧ result x i=true) ∧
  prior x k=true ∧ data x k=b ∧ result x k=b ∧ prior x (k+1)=b

theorem later (Q : Program) (n : Nat) : current Q (n+1)=current Q.rotate n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current,ih,current]

variable {x : Row} {Q : Program} {k a : Nat} {b : Bool}

theorem trace (h : Input x Q.wire true) (s : Suffix x 1 a)
    (ops : ∀ i≤k, (current Q i).op=.imply)
    (z : traceBits a (k+1)=event k b) : Seen x k b := by
  induction k generalizing a x Q with
  | zero =>
    rw [traceStep,traceBits,event] at z
    have d : data x 0=b := by
      change x 7=b
      rw [show x 7=a.testBit 6 from (s 6).symm]
      cases b <;> simpa using z
    have r : result x 0=b := by
      rw [(computer h 0).1,starts h,d,ops 0 (by decide)]
      rfl
    exact ⟨fun i hi => by omega,starts h,d,r,(computer h 0).2.trans r⟩
  | succ k ih =>
    rw [traceStep,event,Nat.pow_succ] at z
    have gt : 0<(2:Nat)^k := Nat.pow_pos (by decide)
    have e : a.testBit 6=true := by
      cases f : a.testBit 6
      · rw [f] at z;cases b <;> simp at z <;> omega
      rfl
    rw [e] at z
    have d : data x 0=true := (s 6).symm.trans e
    have w : Q.op=.imply := ops 0 (by omega)
    have r : result x 0=true := by
      rw [(computer h 0).1,starts h,d,ops 0 (by omega)]
      rfl
    have l := h
    rw [Q.begin] at l
    have z' : traceBits (fast .imply a) (k+1)=event k b := by
      unfold event
      cases b <;> simp at z ⊢ <;> omega
    have s' := l.fast s
    rw [w] at s'
    have b₁ := ih (Q:=Q.rotate) (x:=run x 272) (by
      have u := (instruction h).2
      rw [w,show x 7=true from d] at u
      exact u) s' (fun i hi => by rw [←later]; exact ops _ (by omega)) z'
    rcases b₁ with ⟨t,e₁⟩
    constructor
    · intro i hi
      cases i with
      | zero => exact ⟨starts h,d,r⟩
      | succ i =>
        have u := t i (by omega)
        simp only [prior,data,result,←run_add,Nat.succ_mul] at u ⊢
        rw [←Nat.add_assoc,Nat.add_comm 272 (i*272)] at u
        exact u
    simp only [prior,data,result,←run_add,Nat.succ_mul] at e₁ ⊢
    rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_comm 272 (k*272)] at e₁
    exact e₁

theorem census (d s b : Bool) : Seen (chosen d s b) 12 b :=
  trace (loaded d s b).1 (loaded d s b).2 (fun i hi => script ⟨i,by omega⟩) (table d s b)

theorem controls (d s b : Bool) :
    let y := chosen d s b
    let u := run y 3272
    (∀ i<12, prior y i=true ∧ data y i=true ∧ result y i=true) ∧
    run y 3264 7=b ∧ u 1=b ∧ run y 3536 6=(!b) ∧
    (enabled u ↔ b=true) ∧ ∀ q, use u q=(!b || q) := by
  have t := census d s b
  have w := live (loaded d s b).1 12
  rw [(current R 13).begin] at w
  have e := w.pin
  have a : (current R 13).op=Op.imply := script ⟨13,by decide⟩
  have f := t.2.2.2.1
  rw [result] at f
  rw [a,f] at e
  have z := w.choice (by rw [a];exact Or.inr (Or.inl rfl))
  rw [f] at z
  have k := e.1
  rw [port,←run_add] at k
  exact ⟨t.1,t.2.2.1,t.2.2.2.1,k,z,e.2.2.1⟩

end Rule30.Quad.Command.Recall
