import Rule30.ForwardLoomForgeFirst

/-! A fixed mark detector and a complete physical first sweep of
the cyclic tag table (11,01). The back of the queue is visible as
a train of stored packets, some empty. The later tag computation
is used for the reachability theorem. No unbounded repetition of
the physical sweep is assumed. -/
namespace Rule30.ForwardLoom.Forge

theorem physical (w : Word) :
    let x := code.row w
    (Halts CTS.next marked (start w) ↔ alarm.eventually x) ∧
    (∀t,alarm.fires (run x t) ↔ ∃i,t=date w i ∧ Target w i) ∧
    (∀i,i<w.length →
      decode (run x (period*i+9)) (head w.length i)=emitted (epoch w i)) ∧
    (∀k,k≤w.length → (epoch w k).tape=w.drop k ++
      pending (run x (period*k+9)) w.length k k) ∧
    (∀i,i<w.length →
      decode (run x (period*(w.length+i)+9)) (offset w.length i)=
        emitted (epoch w i)) := by
  refine ⟨intrinsic w,?_⟩
  rw [encoded]
  refine ⟨sound w,?_,queue w,fun i h => (receive w i h).2.2⟩
  intro i h
  rw [run_add]
  exact (sender w i h).2.2.2.2.2.2

theorem generation {w : Word} {i : Nat} (q : Unmarked w) (h : Late w i)
    (u : Earliest w i) :
    marked (epoch w (w.length+1)) ∧
    (∀j,j<w.length+1 → ¬marked (epoch w j)) ∧
    alarm.fires (run (board w) (date w i)) ∧
    (∀t,t<date w i → ¬alarm.fires (run (board w) t)) ∧
    (∀t,t≤period*w.length+58 → ¬alarm.fires (run (change w i) t)) ∧
    (∀t,alarm.fires (run (cut w i) t) ↔
      ∃j,j≠i ∧ check i+t=date w j ∧ Target w j) := by
  obtain ⟨a,b⟩ := h.firstSource u q
  exact ⟨a,b,(first h.target u).1,(first h.target u).2,h.direct u,veto h.target⟩

end Rule30.ForwardLoom.Forge
