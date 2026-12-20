import Rule30.SelectorHead
import Rule30.SelectorPaths

/-!
Composing the two gates and a delay instruction. The clock is
absolute. A prefix may already have generated any number of pulses.
No station needs to know the valuation or the incoming count.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

variable {u v : Trace} {w : List Bool}

structure AtPort (x : Tape) (n i : Nat) (u : Trace) : Prop where
  pulses : Distance x n i
  mark : Mark (steps x (12*i)) n u

theorem AtPort.pass (a : AtPort x n i u) (hn : 2≤n) (f : Works u v w j)
    (p : drop x n=prefixTape w s) : AtPort x (n+width w) (i+j) v := by
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=stack i from a.pulses,p,shiftStock] at t
  obtain ⟨q,z⟩ := packet f hn a.mark t
  refine ⟨Tally.join (Field.across a.pulses t) q,?_⟩
  rw [Nat.mul_add,steps_add]
  exact z

theorem AtPort.read (a : AtPort x n i u)
    (f : ∀ {y : Tape}, Mark y n u → Window y n 34 (Write.code d).testBit →
      Distance y (n+34) 2 ∧ Mark (steps y 24) (n+34) v)
    (p : drop x n=load d s) : AtPort x (n+34) (i+2) v := by
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=stack i from a.pulses,p,Tally.shift,Write.load] at t
  obtain ⟨z,_⟩ := Stage.unpack t
  obtain ⟨q,r⟩ := f a.mark z
  have e := (Write.locked d).periods z i (by rw [At,train_size];exact a.pulses)
  rw [At,train_size] at e
  refine ⟨Tally.join e q,?_⟩
  rw [Nat.mul_add,steps_add]
  exact r

theorem load_end (p : drop x n=load d s) : drop x (n+34)=s := by
  rw [Rec.split,p,Write.load,Rec.tail]

theorem run_fast (hn : 2≤n) (h : Running x n i c) (p : drop x n=fast d s) :
    Running x (n+178) (i+10) (!c && !d) ∧ drop x (n+178)=s := by
  unfold fast at p
  have a : AtPort x n i (register c) := ⟨h.pulses,h.mark⟩
  have q := a.read (fun h w => Write.head hn h w) p
  have z := load_end p
  have t := q.pass (by omega) (fast_path d c) z
  exact ⟨⟨t.pulses,t.mark⟩,Field.endStock z⟩

theorem run_slow (hn : 2≤n) (h : Running x n i c) (p : drop x n=slow d s) :
    Running x (n+232) (i+13) (c || !d) ∧ drop x (n+232)=s := by
  unfold slow at p
  have a : AtPort x n i (register c) := ⟨h.pulses,h.mark⟩
  have e := a.pass hn (leading c) p
  have q := e.read (fun h w => slow_head (by omega) h w) (Field.endStock p)
  have z := load_end (Field.endStock p)
  have t := q.pass (by omega) (slow_path d c) z
  exact ⟨⟨t.pulses,t.mark⟩,Field.endStock z⟩

theorem run_credit (hn : 2≤n) (h : Running x n i c) (p : drop x n=Write.slot d s) :
    Running x (n+152) (i+(8+(plus d c).toNat)) c ∧ drop x (n+152)=s := by
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=stack i from h.pulses,p,Write.shift] at t
  have r := Write.entry hn h.mark t
  refine ⟨⟨Tally.join (Write.across h.pulses t) r.pulses,?_⟩,Write.endStock p⟩
  rw [Nat.mul_add,steps_add]
  exact r.mark

end Rule30.Selector
