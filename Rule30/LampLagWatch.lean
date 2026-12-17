import Rule30.LampLagRepair

/-!
For every comparison that leaves at least one initial copy high,
success is exactly silence through tick 23. There is no separate
synchronization check to impose on the observer. The same physical
gate and the same physical instruction pattern work on both orbits.
-/
namespace Rule30.Quick.LampLag

open LampLoop (Short short alter)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

abbrev Quiet (u : Row) : Prop := ∀ t≤23, ¬alarm.fires (run u t)

/-- All three writes give a high gate and two literal ones.
The last two rounds start in the usual ready state. -/
structure Rapid (u : Row) : Prop where
  silent : Quiet u
  starts : ∀ t≤25, Pace.clocked.fires (run u t) ↔ t=1 ∨ t=9 ∨ t=17 ∨ t=25
  writes : ∀ n<3, (gate true).fires (run u (8*n+7)) ∧
    run u (8*(n+1)) 1=true ∧ run u (8*(n+1)) 2=true
  middle : Short (run u 8)
  final : Short (run u 16)

variable {x : Nat}

theorem tail (x n : Nat) : word (Quick.next x) n=word x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,ih];rfl

theorem Open.boundary (p : Open x) (n : Nat) :
    Ready (word x (n+1)) ∧ run (row x) (8*(n+1))=row (word x (n+1)) := by
  rw [←tail,Nat.mul_succ,Nat.add_comm,run_add,p.pass,p.next.round]
  exact ⟨p.next.stable _,rfl⟩

theorem Open.gateAt (p : Open x) (b : Bool) (n d : Nat) (l : d<8) :
    (gate b).fires (run (row x) (8*n+d)) ↔ d=7 ∧ enable (word x (n+1))=b := by
  cases n with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact p.gates b d l
  | succ n =>
    rw [Nat.mul_succ,Nat.add_comm _ 8,Nat.add_assoc,run_add,p.pass,
      p.next.gates b n d l,tail]

theorem Open.timing (p : Open x) (t : Nat) :
    Pace.clocked.fires (run (row x) t) ↔
      t%8=1 ∧ (t<8 ∨ enable (word x (t/8))=true) := by
  by_cases l : t<8
  · rw [p.clocked t l,Nat.mod_eq_of_lt l,or_iff_left_of_imp (fun _ => l),and_iff_left l]
  obtain ⟨d,rfl⟩ : ∃ d, t=8+d := ⟨t-8,by omega⟩
  rw [run_add,p.pass,Pace.timing p.next,tail,show (8+d)%8=d%8 by omega,
    show (8+d)/8=d/8+1 by omega,or_iff_right l]

theorem Open.highs (p : Open x) :
    success x=true ↔ ∀ n<3, enable (word x (n+1))=true := by
  simp only [success,Bool.and_eq_true,Bool.not_eq_true',high_iff p.next,high_iff p.next.next,
    p.repaired.1,true_and]
  have e : enable (word x 3)=(!mark (Quick.next (Quick.next x))) :=
    p.next.next.update
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ n l
    have : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact a
    · exact b
    change enable (word x 3)=true
    rw [e,c];rfl
  intro h
  have c : enable (word x 3)=true := h 2 (by decide)
  rw [e,Bool.not_eq_true'] at c
  exact ⟨⟨h 0 (by decide),h 1 (by decide)⟩,c⟩

theorem Open.silent (p : Open x) : success x=true ↔ Quiet (row x) := by
  rw [p.highs]
  constructor
  · intro h t l
    have e := p.gateAt false (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega,h _ (by omega)] at e
    intro f
    exact Bool.noConfusion (e.mp f).2
  intro h n l
  have s := h (8*n+7) (by omega)
  rw [alarm,p.gateAt false n 7 (by decide)] at s
  cases e : enable (word x (n+1)) with
  | false => exact False.elim (s ⟨rfl,e⟩)
  | true => rfl

theorem Open.rapid (p : Open x) (s : success x=true) : Rapid (row x) := by
  have h := p.highs.mp s
  have a : Pace.Active (Quick.next x) := ⟨p.next,h 0 (by decide)⟩
  have b : Pace.Active (Quick.next (Quick.next x)) := ⟨p.next.next,h 1 (by decide)⟩
  refine ⟨p.silent.mp s,?_,?_,?_,?_⟩
  · intro t l
    rw [p.timing]
    by_cases m : t<8
    · simp [m];omega
    have e := h (t/8-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    simp [e]
    omega
  · intro n l
    obtain ⟨r,e⟩ := p.boundary n
    rw [e,p.gateAt true n 7 (by decide)]
    exact ⟨⟨rfl,h n l⟩,h n l,r.1.trans (h n l)⟩
  · rw [p.pass]
    refine short a ?_
    have e : enable (Quick.next (Quick.next x))=true := b.2
    rw [p.next.update,nand,Bool.not_eq_true'] at e
    exact e
  rw [show 16=8+8 by decide,run_add,p.pass,p.next.pass]
  simp only [success,Bool.and_eq_true,Bool.not_eq_true'] at s
  exact short b s.2

theorem works_iff (a : Pace.Active x) (i : Fin 4) :
    works x i=true ↔ Quiet (alter (1+↑i.val) (row x)) := by
  rw [LampLoop.alter_row]
  exact (opened a i).silent

theorem rapid (a : Pace.Active x) (i : Fin 4) (h : works x i=true) :
    Rapid (alter (1+↑i.val) (row x)) := by
  rw [LampLoop.alter_row]
  exact (opened a i).rapid h

end Rule30.Quick.LampLag
