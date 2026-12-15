import Rule30.CompassBellApertureSevenShoalQuarter

/-!
Every matched twelve-cell crossing starts with a newly generated
negative ticket. A matching count controls which of the live binary
digits the continuation receives.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal.Counter
open Tag (Bits)
open Well (Fires)
open Gates (Op)
open Store (Instruction)
open Twelve.Quarter.Pair (Has)

variable {g : Op} {n m x k : Nat} {ops : List Instruction} {a b : Bool}

theorem sample (u : Has x a b) (g : Op) (n m : Nat) (ops : List Instruction)
    (i : Nat) (j : i<n+4) (l : i<m+4) :
    let z := run (row g n m x ops) (30*i)
    z 0=false ∧ z 1=false ∧ z 2=false := by
  have e := Twelve.Quarter.paired (Twelve.Quarter.Pair.odd u) g i
    (m+4-i) (n+4-i) (Store.train ops Control.probe)
  rw [Nat.sub_add_cancel (by omega),Nat.add_sub_of_le (by omega)] at e
  dsimp only [row,Twelve.Quarter.full]
  rw [e.eq,show m+4-i=m+4-i-1+1 by omega,Twelve.Quarter.start,Twelve.pack,Twelve.launchBits,
    Control.center,Control.edge,show (2:Int)=1+↑(1:Nat) by decide,Control.right]
  have p : 0<10*(n+4-i) := by omega
  refine ⟨?_,Twelve.blank _,?_⟩
  · rw [Twelve.Quarter.program,Twelve.commands,show 10*(n+4-i)=10*(n+4-i)-1+1 by omega,
      List.replicate_succ]
    rfl
  exact Match.same (n:=12) (y:=1992) (by unfold Twelve.block;omega) 1 (by decide)

theorem fresh (u : Has x a b) {h r : Nat → Nat}
    (p : Path (tape k g n m x ops) (row g n m x ops) h r) (i : Nat)
    (j : i<n+4) (l : i<m+4) :
    let v := tape k g n m x ops
    v.length≤r (30*i) ∧ h (30*i)+(states v (h (30*i))).tape.length≤r (30*i) ∧
    Fires (machine control) false (states v (r (30*i))) :=
  p.blank (sample u _ _ _ _ _ j l)

theorem latest (p : Has x a b) (u : size g n m x ops≤2^k) :
    let v := tape k g n m x ops
    ∃ h r,Path v (row g n m x ops) h r ∧
      (∀ i<min n m+4,Fires (machine control) false (states v (r (30*i)))) ∧
      (∀ i<r (30*(min n m+4)),¬mark v i) ∧
      match event g n m a b ops with
      | none => ¬reaches v
      | some t => First v (r t) := by
  obtain ⟨h,r,c,z⟩ := both p u
  refine ⟨h,r,c,fun i l => (fresh p c i (by omega) (by omega)).2.2,?_,?_⟩
  · intro i l q
    cases e : event g n m a b ops with
    | none =>
      rw [e] at z
      exact z.1 ⟨i,q⟩
    | some t =>
      rw [e] at z
      have bound : 30*(min n m+4)≤t := by
        rw [event] at e
        split at e
        · simp at e;omega
        split at e
        · simp at e;omega
        cases f : Store.verdict ops (value g a b m) <;> rw [f] at e <;> simp at e
        omega
      have b : r (30*(min n m+4))≤r t := by
        rcases Nat.eq_or_lt_of_le bound with eq|lt
        · rw [eq];omega
        exact Nat.le_of_lt (c.order _ _ lt)
      exact z.1.2 i (by omega) q
  cases e : event g n m a b ops <;> rw [e] at z <;> exact z.1

end Rule30.Watched.Control.Seven.Edge.Shoal.Counter
