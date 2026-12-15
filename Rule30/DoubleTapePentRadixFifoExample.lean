import Rule30.DoubleTapePentRadixFifoEdit

/-!
A two-phase cyclic tag example. The live queue alternates forever
between 1 and 01. A single physical edit to its 1, at any depth,
starts a permanent train of alarms on the next return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Example
set_option Elab.async false

def cycle : Cycle := ⟨2,by decide,fun i => if i.val=0 then .both else .empty⟩
def live := cycle.board .one
def side (i : Nat) := decide (i%2=1)
def frame (i : Nat) := run live (19698*i)
def alter (i : Nat) := change (frame i) (side i)

theorem rule (i : Nat) :
    cycle.rulesAt i=if i%2=0 then .both else .empty := rfl

theorem word (i : Nat) :
    cycle.queue .one i=if i%2=0 then .one else .both := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Cycle.queue,rule,ih]
    by_cases h : i%2=0
    · rw [if_pos h,if_pos h,if_neg (by omega)];rfl
    rw [if_neg h,if_neg h,if_pos (by omega)];rfl

theorem active (i : Nat) : (cycle.source .one i).tape=
    if i%2=0 then [true] else [false,true] := by
  rw [(cycle.aligned .one i).1,word];split <;> rfl

theorem emitted (i : Nat) :
    let z := run (frame (2*i+1)) 13677
    z (-253)=false ∧ z (-250)=true ∧
    run z 4 (-251)=false ∧ run z 5 (-251)=true := by
  have h := cycle.trace .one (2*i+1)
  rw [active,if_neg (by omega),run_add] at h
  dsimp only at h
  exact ⟨h.1,h.2.1,h.2.2.1.trans h.1,h.2.2.2.trans h.2.1⟩

theorem quiet : ¬Watch.alarm.eventually live := by
  rintro ⟨t,f⟩
  obtain ⟨i,_,g⟩ := (cycle.report .one t).mp f
  rw [CTS.halted,active] at g
  split at g <;> cases g

theorem one (i : Nat) (j : Int) :
    alter i j≠run live (19698*i+13677) j ↔ j=if i%2=1 then -250 else -253 := by
  rw [run_add]
  change change (frame i) (side i) j≠run (frame i) 13677 j ↔ _
  rw [single,position,pin,side]
  by_cases h : i%2=1 <;> simp [h]

private theorem ends (i : Nat) :
    changed cycle.rulesAt i (cycle.queue .one i).phase (side i)=0 := by
  rw [changed,word,rule,side]
  by_cases k : i%2=0
  · rw [if_pos k,if_pos k,decide_eq_false (by omega)];rfl
  rw [if_neg k,if_neg k,decide_eq_true (by omega)];rfl

theorem triggered (i t : Nat) :
    Watch.alarm.fires (run (alter i) t) ↔ ∃ n,t=6021+19698*n := by
  have e (n : Nat) : state cycle.rulesAt (i+1) 0 n=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,ih,show (0:State)=Block.empty.phase by rfl,action]
      rfl
  have g := (cycle.live .one i).changed_report (side i) t
  rw [ends] at g
  simp only [e,and_true] at g
  exact g

theorem halt (t : Nat) :
    Watch.alarm.fires (run (cycle.board .zero) t) ↔ ∃ n,t=19698*(n+1) := by
  have e (n : Nat) : cycle.queue .zero (n+1)=.empty := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Cycle.queue,ih];rfl
  rw [Cycle.report]
  simp only [CTS.halted,(cycle.aligned .zero _).1]
  constructor
  · rintro ⟨i,v,w⟩
    cases i
    · cases w
    exact ⟨_,v⟩
  rintro ⟨n,v⟩
  exact ⟨n+1,v,by rw [e];rfl⟩

theorem suppressed : ¬Watch.alarm.eventually (change (cycle.board .zero) false) := by
  rintro ⟨t,f⟩
  have h := (cycle.live .zero 0).changed_report false t
  obtain ⟨n,_,a⟩ := h.mp f
  have e (m : Nat) : state cycle.rulesAt 1 (changed cycle.rulesAt 0
      (cycle.queue .zero 0).phase false) m=(cycle.queue .one (m+1)).phase := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [state,ih,Nat.add_comm 1 m,action]
      rfl
  rw [e,word] at a
  split at a <;> exact absurd a (by decide)

theorem header (j : Int) : cycle.board .empty j≠live j ↔ j= -2 := by
  rw [live,Cycle.compiled,Cycle.compiled]
  exact Stream.single _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Example
