import Rule30.CyclicScanBobbinCircuitLiteral

/-! Literal records preserve every later command after reading the target. Changing exactly one output at index i changes a single literal site in the queue, with the other sites unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type}

def constants (v : Word) : Program ι := v.map fun b => .input (.bit b)

theorem unroll (σ : ι → Bool) (v : Word) : evaluate σ (constants v)=v := by
  simp [evaluate,constants,List.map_map,Function.comp_def,Formula.value,Input.read]

theorem literalState (v : Word) : scan 0 (literal v)=scan 0 v := by
  have h := launchAt (fun _ : Unit => false) (constants v)
  rw [read,launchPhase,written,unroll] at h
  exact h

theorem literalVerdict (v : Word) :
    (∃t,line source (literal v) t=[]) ↔ ∃t,line source v t=[] := by
  rw [halt,literalState,←halt]

theorem literalFuture (v : Word) (k : Nat) :
    line source (literal v) ((literal v).length+k)=line source v (v.length+k) := by
  have h (w : Word) : line source w w.length=children (scan 0 w).ones := by
    have a := produced w 0
    rw [Nat.zero_add,show line source w 0=w from rfl] at a
    exact a
  have q : phase (literal v).length=phase v.length := by
    rw [literalWidth]
    apply Fin.ext
    change (15*v.length+v.length%5)%5=v.length%5
    omega
  apply follows q
  rw [h,h,literalState]

theorem marked (p s : Word) :
    ∃u v : Word,u.length=15*p.length+mark (phase p.length) ∧
      ∀b,literal (p++[b]++s)=u++[b]++v := by
  have m (r : Digit) (a z : Word) :
      records r (a++z)=records r a++records (r+phase a.length) z := by
    induction a generalizing r with
    | nil =>
      rw [List.nil_append,List.length_nil,records,List.nil_append]
      have e (j : Digit) : j+phase 0=j := by decide +revert
      rw [e]
    | cons b a ih =>
      rw [List.cons_append,records,ih,records,List.append_assoc,List.length_cons,phase.add]
      have e (i j : Digit) : i+1+j=i+(j+1) := by decide +revert
      rw [e]
  let r := phase p.length
  refine ⟨records 0 p ++ List.replicate (mark r) false,
    List.replicate (14-mark r) false ++ records (r+1) s ++
      List.replicate ((p.length+1+s.length)%5) false,?_,?_⟩
  · rw [List.length_append,recordsWidth,List.length_replicate]
  intro b
  have e (t : Digit) : 0+t=t := by decide +revert
  rw [literal,List.length_append,List.length_append,List.length_singleton,
    List.append_assoc,m,e]
  simp only [List.cons_append,List.nil_append,records,record,List.append_assoc,r]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
