import Rule30.CanalBallotGateRead

/-! Every positive branch has the same first pulse. For negative
branches, the bare medium stays periodic and the seven nontrivial
branches enter a closed set with no further assumptions to the east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate

open Meter.Thirteen (FirstAt)
variable {x : Row} {d : Int} {a b u v : Bool} {t k : Nat}
set_option Elab.async false

theorem Input.early (h : Input x d a b) (u v : Bool) (n : Nat) (l : t<86) :
    ¬hit (path x d u v t) (d-41*↑n) := by
  rw [path,if_pos l]
  split
  · exact h.front.1.dark n _ (by omega)
  exact (h.middle u).1.dark n _ (by omega)

theorem Input.send (h : Input x d a b) (e : result a b u v=true) :
    trace (resume x d u v) d 97 135 ∧ Pulse (run (resume x d u v) 135) d := by
  have g := finalCheck a b u v
  rw [if_pos e] at g
  exact (h.tail u v).emit g (by decide)

theorem Input.arrive (h : Input x d a b) (e : result a b u v=true) (n : Nat) :
    FirstAt (fun t => hit (path x d u v t) (d-41*↑n)) (221+129*n) ∧
    Pulse (path x d u v (221+129*n)) (d-41*↑n) := by
  obtain ⟨g,z⟩ := h.send e
  obtain ⟨⟨r,k⟩,p⟩ := deliver g z n
  rw [show 221+129*n=86+(135+129*n) by omega]
  refine ⟨⟨?_,?_⟩,by rw [after];exact p⟩
  · dsimp only;rw [after];exact r
  intro t l
  by_cases q : t<86
  · exact h.early u v n q
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  dsimp only;rw [after];exact k _ (by omega)

theorem Input.lock (h : Input x d a b) (e : result a b u v=false)
    (p : (a || b || u || v)=true) :
    trace (resume x d u v) d 97 326 ∧ Locked (path x d u v 412) d 423 := by
  have g := finalCheck a b u v
  rw [e,if_neg (by decide),if_pos p] at g
  rw [show 412=86+326 by decide,after]
  exact (h.tail u v).lock g (by decide)

theorem Input.block (h : Input x d a b) (e : result a b u v=false)
    (p : (a || b || u || v)=true) (n t : Nat) :
    ¬hit (path x d u v t) (d-41*↑n) := by
  by_cases q : t<86
  · exact h.early u v n q
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  obtain ⟨r,m⟩ := h.lock e p
  rw [show 412=86+326 by decide,after] at m
  rw [after]
  exact (r.off m.forever) n j

theorem quiet (d : Int) (e : result a b u v=false) (n t : Nat) :
    ¬hit (path (board d a b) d u v t) (d-41*↑n) := by
  cases p : a || b || u || v with
  | true => exact (ready d a b).block e p n t
  | false =>
    simp only [Bool.or_eq_false_iff] at p
    rw [p.1.1.1,p.1.1.2,p.1.2,p.2,genuine,bare]
    exact Poll.calm d 11 n t

theorem pathStep (x : Row) (d : Int) (u v : Bool) (t : Nat) (i : Int) (l : i≤d) :
    path x d u v (t+1) i=Rule30.step (path x d u v t) i := by
  by_cases r : t<62
  · rw [path,if_pos (by omega),path,if_pos (by omega),run]
  by_cases r : t=62
  · subst t
    change switch (run x 63) (d+50) u i=run x 63 i
    rw [switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  by_cases s : t<85
  · rw [path,if_neg (by omega),if_pos (by omega),path,if_neg (by omega),if_pos (by omega),
      show t+1-63=t-63+1 by omega,run]
  by_cases s : t=85
  · subst t
    change switch (run (restart x d u) 23) (d+44) v i=run (restart x d u) 23 i
    rw [switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 86≤t by omega)
  rw [Nat.add_assoc,after,after,run]

theorem resumeAt (x : Row) (d : Int) (u v : Bool) (l : 86≤t) (k : Nat) :
    path x d u v (t+k)=run (path x d u v t) k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_assoc,after,after,run_add]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate
