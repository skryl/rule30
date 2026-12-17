import Rule30.BobbinLogicEnergyGrow
import Rule30.ForwardLoomBobbinRecover

/-! An O(L log L) erasing delay for every specified prefix of L highs.
The same delay and one common schedule suffice for every target. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Branch (sec)
set_option Elab.async false

theorem erase (w : Tape) (k : Nat) (b : mass w<5^k) :
    ∃s : Tape,s.length≤36*k*mass w+1 ∧ below w s=[] := by
  generalize e : mass w=m at *
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    by_cases h : 0<m
    · obtain ⟨u,l,a⟩ := shrink w k (by omega) (by omega)
      obtain ⟨v,d,f⟩ := ih (mass (below w u)) (by omega) (below w u) rfl (by omega)
      refine ⟨u++v,?_,by rw [Action.below.append,f]⟩
      have p := Nat.mul_le_mul_left (36*k) (show mass (below w u)+1≤m by omega)
      rw [Nat.mul_succ] at p
      rw [List.length_append]
      omega
    refine ⟨[0],by simp,?_⟩
    exact List.eq_nil_of_length_eq_zero ((mass.length w 0).trans (by omega))

theorem frontErase (p : Digit) (w : Tape) (k : Nat) (b : 4*w.length<5^k) :
    ∃s : Tape,s.length+1≤144*k*w.length+2 ∧ Recover.Ready p w s := by
  have l := mass.bound (sec w p)
  rw [mass.length] at l
  have r := mass.bound w
  obtain ⟨s,e,h⟩ := erase (sec w p) k (by omega)
  refine ⟨s,?_,h⟩
  have g := Nat.mul_le_mul_left (36*k) (show mass (sec w p)≤4*w.length by omega)
  rw [←Nat.mul_assoc,Nat.mul_right_comm 36 k 4,show 36*4=144 by rfl] at g
  omega

theorem schedule (p : Digit) (w : Tape) (k n : Nat) (b : 4*w.length<5^k)
    (h : 144*k*w.length+2≤n) : ∃s : Tape,s.length+1=n ∧ Recover.Ready p w s := by
  obtain ⟨s,l,e⟩ := frontErase p w k b
  let t := List.replicate (n-(s.length+1)) (0 : Digit)
  refine ⟨s++t,?_,?_⟩
  · rw [List.length_append,show t.length=n-(s.length+1) from List.length_replicate];omega
  unfold Recover.Ready at *
  rw [←List.cons_append,Action.below.append,e]
  exact (Drift.Sends.empty t).2

theorem reset (p : Digit) (w : Tape) (k n : Nat) (b : 4*w.length<5^k)
    (h : 144*k*w.length+2≤n) :
    ∃s : Tape,∀d : State,
      turns ⟨p,w++Recover.suffix p w s d⟩ n=d ∧
      (Recover.suffix p w s d).length≤60*((n+1)/2)^3+5*d.ones.length := by
  obtain ⟨s,e,a⟩ := schedule p w k n b h
  refine ⟨s,?_⟩
  intro d
  rw [←e]
  exact ⟨Recover.reset a d,Recover.size ..⟩

theorem joint (ws : List Tape) : ∃s : Tape,∀w ∈ ws,below w s=[] := by
  induction ws with
  | nil => exact ⟨[],by simp⟩
  | cons w ws ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,_,e⟩ := Recover.erase 0 (below w s)
    refine ⟨s++0::t,?_⟩
    intro v p
    rw [Action.below.append]
    rcases List.mem_cons.mp p with rfl|l
    · exact e
    rw [h _ l]
    exact (Drift.Sends.empty _).2

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
