import Rule30.CompassQueueDegreeRead

/-!
For every input containing a one, the marked slot is reached by
actual Queue appends. Count completed commands and successful
growth operations separately.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Degree
open Pulse (Word)
open Station (Same Travel)

inductive Copies : Row → Nat → Nat → Nat → Prop
  | start {x} : Copies x 0 0 0
  | step {x i b t u r n} : q.Pop x i (some b) (skip i b) →
      Event grow.size (data grow).length x false t →
      Copies (q.after x t) r n u → Copies x (r+b.toNat) (n+1) (t+u)

theorem Copies.travel {x : Row} {r n u : Nat} (p : Copies x r n u) :
    Travel grow x n u := by
  induction p with
  | start => exact .start
  | step _ e _ ih => exact .next e ih

theorem Copies.count {x : Row} {r n u : Nat} (p : Copies x r n u) : r≤n := by
  induction p with
  | start => omega
  | step a _ _ ih =>
    exact Nat.add_le_add ih ((show ∀ b : Bool, b.toNat≤1 by decide) _)

def ready (x : Row) (r s i j z : Nat) :=
  ∃ n t l v, Copies x r n t ∧
    Same q (j+2) (q.after x t) (q.deck l (true::v)) ∧
    s+t=launch l (true::v) ∧ limit (l+3) v=j ∧ l=i+3*n ∧ v.count true+1=z+r

theorem reaches {x : Row} {i j : Nat} (w : Word) (r : Nat)
    (e : limit i w+9*r=j) (a : true∈w) (h : Same q (j+2) x (q.deck i w)) :
    ready x r (launch i w) i j (w.count true) := by
  match w with
  | [] => simp at a
  | false::w =>
    have p : i+2≤j+2 := by unfold limit at e;omega
    obtain ⟨c,g⟩ := Same.command (p:=grow) (j:=i) (b:=false) (w:=w) h
      (by rw [consLimit] at e;omega)
    rw [show production grow i false=[] from rfl,List.append_nil] at g
    rw [consLimit] at e
    obtain ⟨n,t,l,v,b,y,z,f,cnt,popn⟩ :=
      reaches w r e (by simpa using a) g
    exact ⟨_,_,l,v,.step (h.pop p (q.zero ..)) c b,by rw [q.plus];exact y,
      by rw [←Nat.add_assoc,(crossed ..).2,show production grow i false=[] from rfl,List.append_nil,z],f,by omega,by simpa using popn⟩
  | true::w =>
    rw [consLimit] at e
    cases r with
    | zero =>
      exact ⟨0,0,i,w,.start,by rw [q.origin];exact h,rfl,by omega,rfl,by simp⟩
    | succ r =>
      obtain ⟨c,g⟩ := Same.command (p:=grow) (j:=i) (b:=true) (w:=w) h (by omega)
      have b : limit (i+3) (w++output)+9*r=j := by
        unfold limit at *
        rw [List.length_append,show output.length=3 by rfl]
        omega
      have z := (crossed grow i true w).2
      change _=launch (i+3) (w++output) at z
      obtain ⟨n,t,l,v,m,y,d,f,cnt,popn⟩ := reaches (w++output) r b (by simp [output]) g
      refine ⟨_,_,l,v,.step (h.pop (by unfold limit at e;omega) (q.one ..)) c m,
        by rw [q.plus];exact y,by rw [←Nat.add_assoc,z,d],f,by omega,?_⟩
      simp [output] at popn ⊢
      omega
termination_by 3*r+w.length
decreasing_by all_goals simp [output] <;> omega

def localBoard (r t : Nat) (w : Word) :=
  Station.view grow w (k w.length r) (tick t)

theorem preserved (r t : Nat) (w : Word) :
    Same q (k w.length r) (localBoard r t w) (q.deck 0 w) :=
  Station.opened grow w _ _

theorem arrived (r t : Nat) {w : Word} (a : true∈w) :
    ready (localBoard r t w) r (launch 0 w) 0 (slot w.length r) (w.count true) :=
  reaches w r (by unfold limit slot;omega) a (preserved r t w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Degree
