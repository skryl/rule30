import Rule30.Quad.GliderArray

/-! One autonomous scan, including both record operations in every
block, with an exact sampled test of the result of the first write.
Arrival indices are unbounded. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Ruler

def time (i : Nat) := 391+765*i
def edgeAt (i : Nat) := anchor (-255) i
def state (x : Row) (i : Nat) := frame x (time i)

variable {x m : Row} {f : Program} {a b : Bool}

theorem Loaded.orbit (h : Loaded x f a b m) (i : Nat) :
    Port (state x i) (edgeAt i) (a && b) ∧
    Bank (state x i) (edgeAt i) 0 (fun k => f (i+k)) := by
  induction i with
  | zero =>
    rw [show state x 0=frame x 391 by rfl,show edgeAt 0= -255 by decide,
      show (fun k => f (0+k))=f by funext k;rw [Nat.zero_add]]
    exact h.enter
  | succ i ih =>
    have r := ih.2.process ih.1
    rw [show edgeAt (i+1)=edgeAt i-1020 by unfold edgeAt anchor;omega,
      show state x (i+1)=frame (state x i) 765 by
        rw [state,state,←add,show time (i+1)=time i+765 by unfold time;omega]]
    refine ⟨r.2.2,?_⟩
    rw [show (fun k => f (i+1+k))=(fun k => f (i+(k+1))) by
      funext k;rw [show i+1+k=i+(k+1) by omega]]
    exact (r.2.1 765 (Nat.le_refl _)).align (by decide)

theorem Loaded.visits (h : Loaded x f a b m) (i : Nat) :
    Pair (state x i) (edgeAt i) (f i) (a && b) ∧
    ∀ t≤765,Bank (frame x (time i+t)) (edgeAt (i+1)) (63+t) (fun k => f (i+1+k)) := by
  obtain ⟨u,v⟩ := h.orbit i
  have r := v.process u
  refine ⟨r.1,?_⟩
  intro t ht
  rw [add,show edgeAt (i+1)=edgeAt i-1020 by unfold edgeAt anchor;omega]
  intro k
  dsimp only
  rw [show i+1+k=i+(k+1) by omega]
  exact r.2.1 t ht k

theorem visits (f : Program) (a b : Bool) (m : Row) (i : Nat) :
    Pair (state (line f a b m) i) (edgeAt i) (f i) (a && b) :=
  ((prepared f a b m).visits i).1

theorem separate {g : Program} {c e : Bool} {n : Row}
    (h : line f a b m=line g c e n) : f=g ∧ a=c ∧ b=e := by
  have u := (prepared f a b m).start.gate
  have v := (prepared g c e n).start.gate
  rw [h] at u
  have same (k : Nat) (lt : k<510) := (u k lt).trans (v k lt).symm
  refine ⟨?_,(inputs _ _).1.symm.trans ((same 19 (by decide)).trans (inputs c e).1),
    (inputs _ _).2.symm.trans ((same 270 (by decide)).trans (inputs c e).2)⟩
  funext i
  have s := visits f a b m i
  have t := visits g c e n i
  rw [h] at s
  have p := s.first.control.symm.trans t.first.control
  have d := s.first.datum.symm.trans t.first.datum
  have u := s.second.control
  simp only [Bool.not_inj_iff] at p d
  rw [d] at u
  have y := u.symm.trans t.second.control
  simp only [Bool.not_inj_iff] at y
  cases hf : f i
  cases hg : g i
  rw [hf,hg] at p d y
  rw [Job.mk.injEq]
  exact ⟨p,d,y⟩

private theorem atSite {t s : Nat} {j k : Int} {v : Bool}
    (h : run x t j=v) (timeEq : t=s) (siteEq : j=k) : run x s k=v := by
  rwa [←timeEq,←siteEq]

/-- Ordinary Rule 30 observations. The middle two readings at the
same physical site show the decision at the source and at the seam
two ticks later. -/
theorem physical (f : Program) (a b : Bool) (m : Row) (i : Nat) :
    let x := line f a b m
    let q := a && b
    let p := (f i).p
    let d := (f i).d
    run x (392+765*i) (136-255*↑i)=(p ^^ q) ∧
    run x (590+765*i) (87-255*↑i)=(p ^^ q) ∧
    run x (592+765*i) (85-255*↑i)=(!(p && q)) ∧
    run x (594+765*i) (85-255*↑i)=(!(p && q)) ∧
    run x (595+765*i) (84-255*↑i)=output q p d ∧
    run x (596+765*i) (83-255*↑i)=(!(d || output q p d)) := by
  have s := (visits f a b m i).first
  have h := s.changed
  obtain ⟨k,l,u,v,w⟩ := s.transfer
  unfold state at h k l u v w
  rw [←add] at h k l u v w
  unfold frame time edgeAt anchor at h k l u v w
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact atSite h (by omega) (by omega)
  · exact atSite k (by omega) (by omega)
  · exact atSite l (by omega) (by omega)
  · exact atSite u (by omega) (by omega)
  · exact atSite v (by omega) (by omega)
  · exact atSite w (by omega) (by omega)

/-- The first target chooses between two physical arrival sites
and times for the independent second command. -/
theorem selected (f : Program) (a b : Bool) (m : Row) (i : Nat) :
    let x := line f a b m
    let d := (f i).d
    let u := (f i).u
    run x ((if d then 766 else 781)+765*i) ((if d then 13 else 2)-255*↑i)=(!u) ∧
    run x ((if d then 970 else 985)+765*i) ((if d then -38 else -49)-255*↑i)=
      output (a && b) u (!d) := by
  have s := (visits f a b m i).second
  have h := s.control
  have k := s.transfer.2.2.2.1
  unfold state at h k
  rw [←add] at h
  rw [←add,←add] at k
  unfold frame time edgeAt anchor at h k
  dsimp only
  refine ⟨?_,?_⟩
  · refine atSite h ?_ ?_ <;> cases e : (f i).d <;>
      simp only [duration,span,size,Bool.false_eq_true,if_false,if_true] <;> omega
  refine atSite k ?_ ?_ <;> cases e : (f i).d <;>
    simp only [duration,span,size,Bool.false_eq_true,if_false,if_true] <;> omega

theorem detect (f : Program) (m : Row) (i : Nat) :
    run (line f true true m) (596+765*i) (83-255*↑i)=true ↔
    (f i).p=true ∧ (f i).d=false := by
  rw [(physical f true true m i).2.2.2.2.2]
  cases (f i).p <;> cases (f i).d <;> decide

/-- All passed blocks and the trigger return on a common schedule
for each finite prefix. This schedule depends on its size. -/
theorem Loaded.returns (h : Loaded x f a b m) (i s n : Nat) (j : Int)
    (lo : edgeAt (i+1)≤j) :
    frame x (s+interval (2*i+2)*n) j=frame x s j :=
  h.start.returns _ s n j (by unfold edgeAt anchor at lo;unfold marker;omega)

end Rule30.Quad.Glider.Transfer
