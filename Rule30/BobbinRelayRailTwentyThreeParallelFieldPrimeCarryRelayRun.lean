import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySwitch

/-!
The infinite supply is a sequence of 744-ray fields, each with an
independent inhibit bit. Every unread field retains its literal data.
A relay receives a live bit, the command acts on that bit, and the
return field supplies a toggled bit to the next relay.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y a : Tape} {n i j k l m r t : Nat} {b d u : Bool}

def field (d : Bool) := latch++(gate d++word)

theorem span_field (d : Bool) : span (field d)=744 := by
  rw [field,span_append,span_append,size]
  rfl

def stream (a : Tape) (i : Nat) : Tape :=
  fun j => tape (field (a (i+j/744))) Switch.zero (j%744)

theorem advance (a : Tape) (i : Nat) :
    stream a i=tape (field (a i)) (stream a (i+1)) := by
  funext j
  by_cases h : j<744
  · rw [stream,Nat.div_eq_of_lt h,Nat.add_zero,Nat.mod_eq_of_lt h]
    exact Prime.early _ _ _ _ (by rw [span_field];exact h)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 744≤j by omega)
  have d : drop (tape (field (a i)) (stream a (i+1))) 744=stream a (i+1) := by
    simpa only [span_field] using Prime.tail (field (a i)) (stream a (i+1))
  exact Eq.trans (show stream a i (744+r)=stream a (i+1) r by
    rw [stream,stream,show i+(744+r)/744=i+1+r/744 by omega,
        show (744+r)%744=r%744 by omega]) (congrFun d r).symm

theorem unchanged (a : Tape) (i k : Nat) :
    fillTrace (stack k) (stream a i)=stream a i := by
  funext j
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    rw [advance a i,Weight.waiting]
    by_cases h : j<744
    · exact Prime.early _ _ _ _ (by rw [span_field];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 744≤j by omega)
    change drop (tape (field (a i)) _) 744 r=drop (tape (field (a i)) _) 744 r
    rw [←span_field (a i),Prime.tail,Prime.tail]
    exact ih r (by omega) (i+1)

theorem supply (a : Tape) (i : Nat) :
    stream a i=tape latch (tape (gate (a i)) (block (stream a (i+1)))) := by
  rw [advance a i,field,tape_append,tape_append]
  rfl

structure Ready (x : Tape) (n : Nat) (b : Bool) (a : Tape) (i : Nat) : Prop where
  live : Mark x n (prolonged (!b))
  data : drop x n=stream a i

structure Loaded (x : Tape) (n : Nat) (b : Bool) (a : Tape) (i : Nat)
    (s : Tape := block (stream a (i+1))) : Prop where
  live : Mark x n (pattern (label b))
  data : drop x n=tape (gate (a i)) s

theorem Ready.bit (h : Ready x n b a i) : steps x 9 (n+10)=b :=
  Command.bit h.live (h.data.trans (supply a i))

theorem Ready.force (hn : 2≤n) (h : Ready x n b a i) (u : Bool) :
    Loaded (steps (paused x n u) 159) (n+240) u a i := by
  obtain ⟨p,d⟩ := relay hn h.live (h.data.trans (supply a i)) u
  refine ⟨p,?_⟩
  rw [d,Weight.waiting,block,Weight.waiting,unchanged]

theorem Ready.load (hn : 2≤n) (h : Ready x n b a i) :
    Loaded (steps x 168) (n+240) b a i := by
  have k := Ready.force hn h b
  rw [same h.live (h.data.trans (supply a i)),←steps_add] at k
  exact k

def traceOut (b d : Bool) := (stack (enabled b d).toNat).reverse++fork b d

theorem Loaded.command (hn : 2≤n) (h : Loaded x n b a i s) :
    Future (steps x 132) (n+190) (traceOut b (a i)) := by
  have p := h.data
  rw [gate,tape_append] at p
  obtain ⟨v,f⟩ := (signal b (a i)).issue hn h.live p
  have e := v.split.2.future
  apply e.join
  rw [List.length_reverse,stack,train_size,←steps_add]
  rw [Nat.mul_add] at f
  exact f.future

theorem Loaded.marker (hn : 2≤n) (h : Loaded x n b a i s) :
    Mark (steps x 192) (n+264) (pattern (Command.branch b (a i))) :=
  ((select b (a i)).issue hn h.live h.data).2

theorem Loaded.branch (hn : 2≤n) (h : Loaded x n b a i) :
    Mark (steps x 192) (n+264) (pattern (Command.branch b (a i))) ∧
    drop (steps x 192) (n+264)=block (stream a (i+1)) := by
  obtain ⟨v,f⟩ := (select b (a i)).issue hn h.live h.data
  refine ⟨f,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 16 from v,(select b (a i)).after h.data,
      block,Weight.waiting,unchanged]

theorem Loaded.next (hn : 2≤n) (h : Loaded x n b a i) :
    Ready (steps x 360) (n+504) (!b) a (i+1) := by
  obtain ⟨p,d⟩ := Loaded.branch hn h
  obtain ⟨v,f⟩ := (toggle b (a i)).issue (by omega) p d
  rw [show 360=192+168 by rfl,steps_add,show n+504=n+264+240 by omega]
  refine ⟨by rw [Bool.not_not];exact f,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 14 from v,(toggle b (a i)).after d,unchanged]

theorem Ready.next (hn : 2≤n) (h : Ready x n b a i) :
    Ready (steps x 528) (n+744) (!b) a (i+1) := by
  have f := Loaded.next (by omega) (Ready.load hn h)
  rw [←steps_add] at f
  exact f

def phase (b : Bool) (j : Nat) := b ^^ parity j

theorem phase_succ (b : Bool) (j : Nat) : phase b (j+1)=(!phase b j) := by
  unfold phase parity
  by_cases e : j%2=1
  · rw [decide_eq_true e,decide_eq_false (by omega)]
    cases b <;> rfl
  rw [decide_eq_false e,decide_eq_true (by omega)]
  cases b <;> rfl

theorem Ready.repeat (hn : 2≤n) (h : Ready x n b a i) (j : Nat) :
    Ready (steps x (528*j)) (n+744*j) (phase b j) a (i+j) := by
  induction j with
  | zero =>
    have e : phase b 0=b := by cases b <;> rfl
    simpa only [Nat.mul_zero,Nat.add_zero,e] using h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,phase_succ,←Nat.add_assoc]
    exact Ready.next (by omega) ih

theorem Loaded.repeat (hn : 2≤n) (h : Loaded x n b a i) (j : Nat) :
    Loaded (steps x (528*j)) (n+744*j) (phase b j) a (i+j) := by
  induction j with
  | zero =>
    have e : phase b 0=b := by cases b <;> rfl
    simpa only [Nat.mul_zero,Nat.add_zero,e] using h
  | succ j ih =>
    have f := Ready.load (by omega) (Loaded.next (by omega) ih)
    rw [←steps_add] at f
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,phase_succ,←Nat.add_assoc]
    exact f

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
