import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowCode

/-! Translate the existing counter remainder machine to a total table. The terminal code repeats and retains both registers. The detector can sample the unmodified divisibility cell. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

variable {m : Nat} {p : Two.Ray.Table m}

def reserved (p : Two.Ray.Table m) := ∀q,p q=.halt ↔ q.val=m

def table (p : Two.Ray.Table m) : Machine where
  d := Two.Residue.radix m
  pos := (Two.Residue.compile p).pos
  rows r := if r.val=0 then some ⟨Two.Residue.radix m,0⟩
    else Option.map (adjust m) ((Two.Residue.compile p).lookup (r.val-1))

theorem labels (p : Two.CM.Table) : reserved (m:=p.length) (Two.CM.program p) := by
  intro q
  by_cases w : q.val<p.length
  · rw [Two.CM.program]
    simp only [List.getElem?_eq_getElem w]
    cases p[q.val] <;> simp <;> omega
  have v : q.val=p.length := by have := q.isLt;omega
  simp [Two.CM.program,v,List.getElem?_eq_none (Nat.le_refl p.length)]

theorem stutter (p : Two.Ray.Table m) {i : Nat} (e : i%Two.Residue.radix m=0) :
    (table p).next i=i := by
  have k := Nat.mod_add_div i (Two.Residue.radix m)
  rw [e,Nat.zero_add] at k
  simp only [Machine.next,Machine.lookup,table,e,if_true,Line.eval,Nat.add_zero,k]

theorem lookup (p : Two.Ray.Table m) (c : Two.Ray.State m) (g : c.pc.val≠m) :
    (table p).lookup (code c)=Option.map (adjust m)
      ((Two.Residue.compile p).lookup (Two.Residue.encode c)) := by
  have t := (digits g).1
  change (if code c%Two.Residue.radix m=0 then some _ else Option.map _
    ((Two.Residue.compile p).lookup (code c%Two.Residue.radix m-1)))=_
  rw [t,if_neg (by omega),Nat.add_sub_cancel]
  simp only [Machine.lookup,Two.Residue.compile,Nat.mod_mod]

theorem transition (h : reserved p) (c : Two.Ray.State m) :
    (table p).next (code c)=code (Two.step p c) := by
  by_cases g : c.pc.val=m
  · rw [stutter p ((marked c).mpr g),Two.step,(h _).mpr g]
  have v := Two.Residue.action p c
  have u : ¬(Two.Residue.compile p).done (Two.Residue.encode c) :=
    fun x => g ((h _).mp ((Two.Residue.test p c).mp x))
  cases k : (Two.Residue.compile p).lookup (Two.Residue.encode c) with
  | none => exact False.elim (u k)
  | some e =>
    have w : Shape m e := Two.Residue.shape p _ e k
    rw [Machine.next,k] at v
    rw [Machine.next,lookup p c g,k]
    change (adjust m e).eval (code c/Two.Residue.radix m)=_
    rw [(digits g).2,adjusted w,code,←v]
    rfl

theorem simulate (h : reserved p) (c : Two.Ray.State m) (n : Nat) :
    iterateSource (table p).next (code c) n=code (iterateSource (Two.step p) c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iterateSource,transition h,ih,iterateSource]

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
