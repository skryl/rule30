import Rule30.Quad.Loop
import Rule30.MotionDriver

/-!
Direct bridges between a four-state packet and the positive-speed
return carrier. The input adapter translates one unrestricted raw
site to states 1 and 3. The output adapter emits an ordinary return
carrier from states 2 and 0.
-/
namespace Rule30.Quad.Adapter
open Packet Plan.Packed
open Motion (Left)
open Center.Reverse (word short)
open Center (word_bit)
open Preload (Bits Before rewind)
open ReturnMemory (Out outgoing)
open FiniteDriver (Machine)

def write (a n : Nat) (v : Bits) (i : Nat) :=
  if i<n then a.testBit (n-1-i) else v (i-n)

variable {x : Row} {j : Int} {a n t : Nat} {v : Bits} {b : Bool}

theorem written (h : ∀ k, Before x j k (write a n v)) :
    Has x (j-↑n) n a ∧ ∀ k, Before x (j-↑n) k v := by
  constructor
  · intro i hi
    have w := h n (n-1-i) (by omega)
    symm
    rwa [write,if_pos (by omega),show n-1-(n-1-i)=i by omega,
      show j-1-↑(n-1-i)=j-↑n+↑i by omega] at w
  intro k i hi
  have w := h (n+k) (n+i) (by omega)
  rwa [write,if_neg (by omega),show n+i-n=i by omega,
    show j-1-↑(n+i)=j-↑n-1-↑i by omega] at w

theorem beat (h : Before x j n (rewind a t v)) (r : Has x j (2*t) a) :
    Before (run x t) (j+↑t) n v := by
  induction t generalizing v with
  | zero => simpa [rewind,run] using h
  | succ t ih =>
    rw [rewind] at h
    rw [run,show j+↑(t+1)=j+↑t+1 by omega]
    exact (ih h (fun i hi => r i (by omega))).next (r.after t (by omega))

def feed (a n t : Nat) (v : Bits) := write a n (rewind a t v)
def driver (a n t : Nat) :=
  (Machine.delay (fun i => a.testBit (n-1-i)) n).comp (BranchLoop.rewindDriver a t)

theorem feed_run (a n t : Nat) (v : Bits) :
    (driver a n t).run v = feed a n t v := by
  funext i
  rw [driver,Machine.combine,BranchLoop.rewind_run,Machine.delay_ok,feed,write]

def sensor : Nat := 0x4fc51f84
def sample (b : Bool) : Q := if b then 3 else 1
def entry := feed sensor 34 10

set_option maxRecDepth 5000 in
private theorem reads : ∀ i : Fin 256,
    agree 22 (evolve (join 1 34 sensor i.val) 10) (state (sample (i.val.testBit 0))) = true :=
  by decide +kernel

theorem input (h : Left x (j-1) (entry v)) :
    Loop.Live (run x 10) (j-24) (sample (x j)) v := by
  obtain ⟨m,p⟩ := written (x:=x) (j:=j) (a:=sensor) (n:=34) (v:=rewind sensor 10 v)
    (fun _ i _ => h i)
  rw [show (↑(34:Nat):Int)=34 by rfl] at m p
  have ext : Has x (j-34+↑(34:Nat)) 8 (word x j 8) := by
    rw [show j-34+↑(34:Nat)=j by omega]
    exact fun _ hi => word_bit _ _ hi
  have whole := m.append ext
  have ok := reads ⟨_,short x j 8⟩
  change agree 22 (evolve (join 1 34 sensor (word x j 8)) 10)
    (state (sample ((word x j 8).testBit 0))) = true at ok
  rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at ok
  rw [show j-24=j-34+↑(10:Nat) by omega]
  exact ⟨fun n => beat (p n) (fun _ hi => m _ (by omega)),
    (whole.after 10 (m:=22) (by decide)).replace (by decide) ok⟩

def reflector : Nat := 0x1e8d
def outgoingState (b : Bool) : Q := if b then 0 else 2
def exit := feed reflector 13 6

private def endWord (b : Bool) : Nat := if b then 0x11a9 else 0x81d

private theorem emits : ∀ b,
    agree 13 (evolve (join 1 13 reflector (state (outgoingState b))) 6) (endWord b) = true ∧
    (outgoing b).testBit (endWord b) = true ∧ endWord b < 2^13 := by decide +kernel

theorem output (h : Loop.Live x j (outgoingState b) (exit v)) :
    Left (run x 6) (j-8) v ∧ Out (run x 6) (j-8) b := by
  obtain ⟨m,p⟩ := written (n:=13) (a:=reflector) (v:=rewind reflector 6 v) h.strip
  rw [show (↑(13:Nat):Int)=13 by rfl] at m p
  have whole := m.append (m:=22) (b:=state (outgoingState b))
    (by rw [show j-13+↑(13:Nat)=j by omega];exact h.state)
  have out := (whole.after 6 (m:=13) (by decide)).replace (by decide) (emits b).1
  constructor
  · intro i
    rw [show j-8-i=j-13+↑(6:Nat)-1-i by omega]
    exact beat (p (i+1)) (fun _ hi => m _ (by omega)) i (by omega)
  have e : word (run x 6) (j-8+1) 13 = endWord b := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<13
    · rw [word_bit _ _ lt,show j-8+1=j-13+↑(6:Nat) by omega]
      exact (out i lt).symm
    have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (emits b).2.2 le)]
  rw [Out,Center.Cycle.Member,e]
  exact (emits b).2.1

end Rule30.Quad.Adapter
