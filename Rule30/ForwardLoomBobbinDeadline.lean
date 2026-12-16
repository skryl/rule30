import Rule30.ForwardLoomBobbinCubicBound
import Rule30.ForwardLoomBobbinRaceWrite

/-! An unfinished cubic timer has two independent useful invariants at
every even generation. A phase-four sweep leaves a nonempty 3-free
word. The ordinary sweep and its successor read no 4s. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
open Cubic

def Soft (u : Tape) := ∀r∈u,r.val<3

/-- The neutral phase-four response need not be nonempty. -/
structure Clear (u : Tape) : Prop where
  write : (send 4 u).write=4
  safe : ∀r∈(send 4 u).ones,r≠3

structure Flat (q : Digit) (u : Tape) : Prop where
  write : (send q u).write=q
  old : ∀r∈u,r≠4
  new : ∀r∈(send q u).ones,r≠4

structure Ready (u : Tape) : Prop where
  clear : Clear u
  flat : Flat 0 u

def Awake (u : Tape) := Ready u ∧ (send 4 u).ones≠[]

variable {u v : Tape} {q : Digit}

theorem Soft.join (a : Soft u) (b : Soft v) : Soft (u++v) := by
  intro r h
  exact (List.mem_append.mp h).elim (a r) (b r)

theorem encodes (u : Tape) : Soft (Cubic.code u) := by
  intro d h
  obtain ⟨r,_,e⟩ := List.mem_flatMap.mp h
  have a : ∀r,Soft (Cubic.pack r) := by unfold Soft;decide
  exact a r d e

theorem blank (i : Nat) : Soft (Cubic.zeros i) := by
  intro d h
  rw [(List.mem_replicate.mp h).2]
  decide

theorem out (h : (send q u).write=q) (v : Tape) :
    (send q (u++v)).ones=(send q u).ones++(send q v).ones := by
  rw [send.append,h];rfl

theorem Flat.join (a : Flat q u) (b : Flat q v) : Flat q (u++v) := by
  refine ⟨by rw [send.append,a.write];exact b.write,?_,?_⟩
  · intro r h
    exact (List.mem_append.mp h).elim (a.old r) (b.old r)
  rw [out a.write]
  intro r h
  exact (List.mem_append.mp h).elim (a.new r) (b.new r)

theorem Clear.join (a : Clear u) (b : Clear v) : Clear (u++v) := by
  refine ⟨by rw [send.append,a.write];exact b.write,?_⟩
  rw [out a.write]
  intro r h
  exact (List.mem_append.mp h).elim (a.safe r) (b.safe r)

theorem Ready.join (a : Ready u) (b : Ready v) : Ready (u++v) :=
  ⟨a.clear.join b.clear,a.flat.join b.flat⟩

theorem Awake.join (a : Awake u) (b : Ready v) : Awake (u++v) := by
  refine ⟨a.1.join b,?_⟩
  rw [out a.1.clear.write]
  exact fun e => a.2 (List.append_eq_nil_iff.mp e).1

theorem Soft.ordinary (a : Soft u) : Flat 0 u ∧ Flat 1 u ∧ Clear u ∧
    ∀r∈(send 0 u).ones,r≠3 := by
  induction u with
  | nil => exact ⟨⟨rfl,by simp,by simp [send.nil]⟩,⟨rfl,by simp,by simp [send.nil]⟩,
      ⟨rfl,by simp [send.nil]⟩,by simp [send.nil]⟩
  | cons d u ih =>
    obtain ⟨w,x,y,z⟩ := ih (fun r h => a r (List.mem_cons_of_mem _ h))
    have one : ∀d : Digit,d.val<3 →
        (send 0 [d]).write=0 ∧ (send 1 [d]).write=1 ∧ (send 4 [d]).write=4 ∧
        (∀r∈(send 0 [d]).ones,r≠3 ∧ r≠4) ∧
        (∀r∈(send 1 [d]).ones,r≠4) ∧ (∀r∈(send 4 [d]).ones,r≠3) := by decide
    have h := a d List.mem_cons_self
    obtain ⟨p,q,m,c,f,g⟩ := one d h
    have l : ∀r∈[d],r≠4 := by simp;intro e;subst d;contradiction
    refine ⟨Flat.join ⟨p,l,fun r i => (c r i).2⟩ w,Flat.join ⟨q,l,f⟩ x,
      Clear.join ⟨m,g⟩ y,?_⟩
    rw [show d::u=[d]++u from rfl,out p]
    intro r h
    exact (List.mem_append.mp h).elim (fun i => (c r i).1) (z r)

theorem Soft.ready (a : Soft u) : Ready u := ⟨a.ordinary.2.2.1,a.ordinary.1⟩

theorem Soft.live (a : Soft u) (h : u≠[]) : (send 0 u).ones≠[] := by
  cases u with
  | nil => contradiction
  | cons d u =>
    have c : ∀d : Digit,d.val<3 → put 0 d≠[] := by decide
    rw [send.cons]
    exact fun e => c d (a d List.mem_cons_self) (List.append_eq_nil_iff.mp e).1

theorem close (a : Soft u) (h : u≠[]) : Awake ([3] ++ (u ++ [3,3,3,3])) := by
  obtain ⟨x,y,_,z⟩ := a.ordinary
  have f : send 4 ([3]++(u++[3,3,3,3]))=⟨4,(send 0 u).ones⟩ := by
    rw [send.append,show send 4 [3]=⟨0,[]⟩ from rfl,pre.nil,send.append,x.write,
        show send 0 [3,3,3,3]=⟨4,[]⟩ from rfl]
    simp [pre]
  have g : send 0 ([3]++(u++[3,3,3,3]))=⟨0,(send 1 u).ones⟩ := by
    rw [send.append,show send 0 [3]=⟨1,[]⟩ from rfl,pre.nil,send.append,y.write,
        show send 1 [3,3,3,3]=⟨0,[]⟩ from rfl]
    simp [pre]
  refine ⟨⟨⟨by rw [f],by rw [f];exact z⟩,⟨by rw [g],?_,by rw [g];exact y.new⟩⟩,
    by rw [f];exact a.live h⟩
  intro r m
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at m
  rcases m with e|(b|e)
  · rw [e];decide
  · exact x.old _ b
  rw [e];decide

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
