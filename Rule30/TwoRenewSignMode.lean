import Rule30.TwoRenewSignResume

/-!
A single live edit after the comparator chooses the opposite
signed step on exactly the same operand and the same receiver.
-/
namespace Rule30.Two.Renewal.Sign.Query
open Feedback.Five (detector)
open Recurrent (translate toggle)
open Routing.Op (LeftEq)

def commandTime (q : Query) := 13*q.cost+2
def commandSite (q : Query) : Int := 2-6*q.cost

theorem command (q : Query) (n k : Nat) :
    run (q.board n k) q.commandTime (q.place k+q.commandSite)=(!q.accept) := by
  rw [at_site]
  have h := (q.issued n k (q.target k)).2
  rw [port_site] at h
  rw [show q.place k+q.commandSite-q.place k=0+2-6*q.cost by unfold commandSite;omega]
  exact h

def other (q : Query) (n k : Nat) :=
  toggle (q.port (q.initial n k (q.target k))) 0

theorem prepared (q : Query) (n k : Nat) :
    Ready (q.other n k) n k (q.target k) ∧ q.other n k 0=q.accept := by
  obtain ⟨h,e⟩ := q.issued n k (q.target k)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i l
    rw [other,toggle,if_neg (by omega),h.1 i l]
  · rw [other,toggle,if_neg (by decide),h.2]
  rw [other,toggle,if_pos rfl,e,Bool.not_not]

theorem opposed (q : Query) (n k : Nat) (l : n/2<4^k) :
    let v := q.port (q.initial n k (q.target k))
    let w := q.other n k
    rawInput v k=n ∧ rawInput w k=n ∧
      value v k=result n (!q.accept) ∧ value w k=result n q.accept := by
  obtain ⟨p,t⟩ := q.issued n k (q.target k)
  obtain ⟨b,u⟩ := q.prepared n k
  have r := p.read l
  have s := b.read l
  rw [t] at r
  rw [u] at s
  exact ⟨r.1,s.1,r.2.1,s.2.1⟩

theorem case_split (q : Query) (n k t : Nat) (l : n/2<4^k) :
    detector.fires (run (q.edit n k q.commandTime q.commandSite) t) ↔
      q.commandTime+t=q.date k ∧ q.halts ∧ n≤1 := by
  obtain ⟨b,g⟩ := q.prepared n k
  obtain ⟨f,e,_⟩ := b.release l
  rw [g] at e
  have z : q.other n k=fun i =>
      toggle (run (q.initial n k (q.target k)) q.commandTime) q.commandSite
        (i-(6*q.cost-2)) := by
    funext i
    rw [other,toggle,port_site,toggle,commandTime,commandSite]
    simp only [show i+2-6*q.cost=i-(6*q.cost-2) by omega,
      show i=0 ↔ i-(6*q.cost-2)=2-6*q.cost by omega]
  have u (j : Int) :
      run (toggle (run (q.initial n k (q.target k)) q.commandTime) q.commandSite)
        (q.elapsed k-q.commandTime) (j-q.distance k)=start (main (q.other n k)) k j := by
    rw [raw,z]
    unfold main
    rw [translate,←run_add,translate]
    unfold elapsed commandTime distance
    rw [show 13*q.cost+10+26*k-(13*q.cost+2)=8+26*k by omega,
      show j-(6*q.cost+6+18*k)=j-18*k-8-(6*q.cost-2) by omega]
  rw [q.resume _ _ _ _ l (by unfold elapsed commandTime;omega)
      (by unfold commandSite commandTime offset;omega) u f t,
    ←signalled,e,decide_eq_true_eq,←q.accepted,result]
  cases q.accept <;> simp <;> omega

end Rule30.Two.Renewal.Sign.Query
