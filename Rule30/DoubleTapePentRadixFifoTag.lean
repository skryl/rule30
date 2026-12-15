import Rule30.DoubleTapePentRadixFifoWatch

/-!
Cyclic tag on a closed four-word language. Every appendant may be
empty, 0, 1 or 01. These four words are also the admitted initial
queues. The program may have arbitrarily many phases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
set_option Elab.async false

structure Cycle where
  size : Nat
  positive : 0<size
  rules : Fin size → Block

namespace Cycle

def program (p : Cycle) : CTS.Program :=
  ⟨p.size,p.positive,fun i => (p.rules i).bits⟩

def index (p : Cycle) (i : Nat) : Fin p.size := ⟨i%p.size,Nat.mod_lt _ p.positive⟩
def rulesAt (p : Cycle) (i : Nat) := p.rules (p.index i)
def queue (p : Cycle) (q : Block) : Nat → Block
  | 0 => q
  | i+1 => (p.rulesAt i).step (queue p q i)
def source (p : Cycle) (q : Block) :=
  iterateSource CTS.next (CTS.initial p.program q.bits)

def initial : List Bool → State
  | [false] => 1
  | [true] => 4
  | [false,true] => 2
  | _ => 0

def encoder (p : Cycle) := Watch.compile (plan p.rulesAt) 0 p.size initial
def board (p : Cycle) (q : Block) := p.encoder.row q.bits

def Aligned (p : Cycle) (i : Nat) (q : Block) (c : CTS.Config p.program) :=
  c.tape=q.bits ∧ (c.tape≠[] → c.phase=p.index i)

variable {p : Cycle} {i : Nat} {q : Block} {c : CTS.Config p.program}

theorem starts (p : Cycle) (q : Block) :
    p.Aligned 0 q (CTS.initial p.program q.bits) := by
  refine ⟨rfl,fun _ => Fin.ext ?_⟩
  exact Nat.zero_mod _ |>.symm

theorem Aligned.step (h : p.Aligned i q c) :
    p.Aligned (i+1) ((p.rulesAt i).step q) (CTS.next c) := by
  rcases c with ⟨v,w⟩
  obtain ⟨a,b⟩ := h
  change w=q.bits at a
  subst w
  have f : (p.index i).val.succ%p.program.size=(p.index (i+1)).val := by
    change (i%p.size+1)%p.size=(i+1)%p.size
    rw [Nat.mod_add_mod]
  cases q
  · exact ⟨rfl,fun n => False.elim (n rfl)⟩
  · exact ⟨rfl,fun n => False.elim (n rfl)⟩
  · have e : v=p.index i := b (by intro e;cases e)
    subst v
    exact ⟨rfl,fun _ => Fin.ext f⟩
  have e : v=p.index i := b (by intro e;cases e)
  subst v
  exact ⟨rfl,fun _ => Fin.ext f⟩

private theorem successor (p : Cycle) (c : CTS.Config p.program) (i : Nat) :
    iterateSource CTS.next c (i+1)=CTS.next (iterateSource CTS.next c i) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => exact ih (CTS.next c)

theorem aligned (p : Cycle) (q : Block) (i : Nat) :
    p.Aligned i (p.queue q i) (p.source q i) := by
  induction i with
  | zero => exact starts p q
  | succ i ih =>
    rw [queue,source,successor]
    exact ih.step

theorem repeats (p : Cycle) : Watch.repeats (plan p.rulesAt) 0 p.size := by
  refine ⟨p.positive,fun i _ => ?_⟩
  have e : p.index (i+p.size)=p.index i := by
    apply Fin.ext
    exact Nat.add_mod_right _ _
  rw [plan,plan,rulesAt,rulesAt,e]

theorem compiled (p : Cycle) (q : Block) :
    p.board q=row p.rulesAt q.phase := by
  rw [board,encoder,Watch.compile,(Watch.expanded p.repeats).built]
  cases q <;> rfl

theorem budget (p : Cycle) (q : Block) :
    let t := 19698*p.size
    (p.encoder.data q.bits).length+p.encoder.left.bits.length≤2+t+44+2^(2*t) := by
  simpa only [encoder,Nat.zero_add] using
    Watch.budget (plan p.rulesAt) 0 p.size initial q.bits

theorem runs (p : Cycle) (q : Block) (i : Nat) :
    state p.rulesAt 0 q.phase i=(p.queue q i).phase := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state,Nat.zero_add,ih,action,queue]

theorem live (p : Cycle) (q : Block) (i : Nat) :
    Ready p.rulesAt i (run (p.board q) (19698*i)) (p.queue q i).phase := by
  rw [compiled]
  have e := (start p.rulesAt q.phase).later i
  rwa [runs,Nat.zero_add] at e

theorem report (p : Cycle) (q : Block) (t : Nat) :
    Watch.alarm.fires (run (p.board q) t) ↔
      ∃ i, t=19698*i ∧ CTS.halted (p.source q i) := by
  rw [compiled,Fifo.report]
  simp only [runs,Block.active,CTS.halted,(p.aligned q _).1]

theorem trace (p : Cycle) (q : Block) (i : Nat) :
    let z := run (p.board q) (19698*i+13677)
    let w := (p.source q i).tape
    z (-253)=w.headD false ∧ z (-250)=w.tail.headD false ∧
      run z 4 (-251)=z (-253) ∧ run z 5 (-251)=z (-250) := by
  have h := (p.live q i).trace
  rw [Block.digits] at h
  dsimp only at h ⊢
  rw [run_add,(p.aligned q i).1,h.1,h.2.1,←run_add _ 13677 4,←run_add _ 13677 5]
  exact ⟨rfl,rfl,h.2.2⟩

def sim (p : Cycle) : Simulation (@CTS.next p.program) CTS.halted Watch.alarm where
  Rel c x := ∃ i q,p.Aligned i q c ∧ Ready p.rulesAt i x q.phase
  finish := by
    rintro c x ⟨i,q,g,a⟩ h
    refine ⟨0,(a.window (by decide)).mpr ⟨rfl,?_⟩⟩
    rw [Block.active,←g.1];exact h
  advance := by
    rintro c x ⟨i,q,g,a⟩ h
    refine ⟨19698,by decide,⟨_,_,g.step,?_⟩,?_⟩
    · have e := a.step
      rwa [action] at e
    intro j l f
    have u := (a.window l).mp f
    exact h (g.1.trans (Block.active q |>.mp u.2))

theorem correct (p : Cycle) (q : Block) :
    Halts CTS.next CTS.halted (CTS.initial p.program q.bits) ↔
      Watch.alarm.eventually (p.board q) := by
  apply p.sim.correct
  rw [compiled]
  exact ⟨0,q,p.starts q,start _ _⟩

end Cycle
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
