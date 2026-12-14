import Rule30.Quad.Growth

/-!
Diagnostic comparisons on the stationary 272-tick orbit. A write can
replace its answer at tick 35. A stored bit can be replaced at any
round boundary beyond the carrier. Both operations preserve the
controller and allow the same recurrence to continue.
-/
namespace Rule30.Quad.Remote
open Compact (processor Suffix sampleWord fromSample history)
open Station (Ready)
open Fresh (assign)

structure State (x : Row) (a : Nat) : Prop where
  word : Suffix x 1 a
  ready : ∃ b, Ready x processor b

variable {x : Row} {a : Nat} {b : Bool}

theorem seed (b : Bool) (u : Nat) :
    State (Station.seed processor b u) (Station.payload b u) :=
  ⟨Compact.initial b u,b,Station.prepared processor b u⟩

def tick (i : Nat) := i*272+35
def bit (a i : Nat) := (sampleWord (history a i)).testBit 0

theorem State.future (h : State x a) (n : Nat) :
    State (run x (n*272)) (history a n) := by
  obtain ⟨b,q⟩ := h.ready
  exact ⟨Compact.epochs q h.word n,_,q.forever n⟩

theorem State.read (h : State x a) (i : Nat) : run x (tick i) 1=bit a i := by
  obtain ⟨b,q⟩ := (h.future i).ready
  rw [tick,run_add]
  exact Compact.observed q (h.future i).word

theorem State.report (h : State x a) (t : Nat) :
    Compact.alarm.fires (run x t) ↔ ∃ i, t=tick i ∧ bit a i=true := by
  obtain ⟨b,q⟩ := h.ready
  rw [Compact.fires,Compact.phase_iff q]
  constructor
  · rintro ⟨⟨i,rfl⟩,s⟩
    exact ⟨i,rfl,(h.read i).symm.trans s⟩
  rintro ⟨i,rfl,s⟩
  exact ⟨⟨i,rfl⟩,(h.read i).trans s⟩

def fill (a i : Nat) (v : Bool) := a ^^^ ((a.testBit i ^^ v).toNat <<< i)

theorem filled (a i : Nat) (v : Bool) (k : Nat) :
    (fill a i v).testBit k=if k=i then v else a.testBit k := by
  have u (b : Bool) : (b.toNat <<< i).testBit k=if k=i then b else false := by
    cases b <;> simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
  rw [fill,Nat.testBit_xor,u]
  split
  · subst k;cases a.testBit i <;> cases v <;> rfl
  exact Bool.xor_false _

theorem suffix (s : Suffix x 1 a) (i : Nat) (v : Bool) :
    Suffix (assign x (1+↑i) v) 1 (fill a i v) := by
  intro k
  simp only [filled,s k,assign,show (1+(k:Int)=1+↑i)=(k=i) by apply propext;omega]

theorem State.replace (h : State x a) (i : Nat) (hi : 13≤i) (v : Bool) :
    State (assign x (1+↑i) v) (fill a i v) := by
  obtain ⟨b,q⟩ := h.ready
  refine ⟨suffix h.word i v,b,?_,?_⟩
  · intro j
    rw [assign,if_neg (by omega)]
    exact q.left j
  have same : Center.Reverse.word (assign x (1+↑i) v) (0+1) 13=
      Center.Reverse.word x (0+1) 13 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases small : k<13
    · rw [Center.word_bit _ _ small,Center.word_bit _ _ small,assign,if_neg (by omega)]
    have p := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) p)]
  rw [ReturnMemory.Out,Center.Cycle.Member,same]
  exact q.data

def issue (x : Row) (v : Bool) := assign (run x 35) 1 v
def send (x : Row) (v : Bool) := run (issue x v) 237
def next (a : Nat) (v : Bool) := fromSample (fill (sampleWord a) 0 v)

theorem actual (x : Row) :
    send x (run x 35 1)=run x 272 := by
  have same : issue x (run x 35 1)=run x 35 := by
    funext i
    rw [issue,assign]
    split
    · subst i;rfl
    rfl
  rw [send,same,←run_add]

theorem State.issued (h : State x a) (v : Bool) :
    Compact.AtRead (issue x v) ∧ Suffix (issue x v) 1 (fill (sampleWord a) 0 v) := by
  obtain ⟨b,q⟩ := h.ready
  have z := Compact.exposure q h.word
  constructor
  · intro i
    rw [issue,assign,if_neg (by omega)]
    exact z.1 i
  exact suffix z.2 0 v

theorem State.send (h : State x a) (v : Bool) : State (send x v) (next a v) := by
  obtain ⟨p,s⟩ := h.issued v
  have y := p.finish s
  exact ⟨y.2,_,y.1⟩

end Rule30.Quad.Remote
