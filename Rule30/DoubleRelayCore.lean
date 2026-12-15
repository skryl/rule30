import Rule30.DoublePulseBranch

/-!
Two 64-tick conditional debits at the signed zero station. A single
row holds the command sequence. The input flag at site 10 encodes
C=0 or C=2. At each step the actual output of the joint-zero gate
selects the debit. For the diagnostic comparison only, either output
may be replaced just after it is produced.
-/
namespace Rule30.Double.Relay
open Rotor.Front.Pair.Compass
open Switch (Strip)

def initial (a : Bool) : State := ⟨0,0,2*(a.toNat:Int)⟩
def middle (a r : Bool) : State := ⟨15,0,2*(a.toNat:Int)-r.toNat⟩
def finish (a r s : Bool) : State := ⟨14,-1,2*(a.toNat:Int)-r.toNat-s.toNat⟩

/-- The same physical sites decode all signed C values from -2 to 2. -/
def amount (x : Row) : Int :=
  if x 10 then (if x 26 ^^ x 32 then -1 else 1) * (if x 18 then 1 else 2) else 0

structure Reading (x : Row) (q : State) : Prop where
  b : x 9=decide (q.b≠0)
  c : x 10=decide (q.c≠0)
  parity : x 18=q.q
  negative : (x 26 ^^ x 32)=decide (q.c<0)
  exact : amount x=q.c
  report : Report x q.tag

variable {x : Row} {q : State} {j : Int} {w : Nat}

theorem Reading.gate (h : Reading x q) (hb : q.b=0) :
    run x 1 9=decide (q.c≠0) := by
  have a : Four.Signed.alarm.fires x := h.report.2.mpr
    (fun e => (State.tag_eq_zero _ |>.mp e).1 hb)
  change Rule30.step x 9=_
  rw [(Double.gate a).1,h.b,h.c,decide_eq_false (fun e => e hb),Bool.false_or]

/-- Only site 9 of the successor is set. The remaining 63 ticks
evolve without intervention. -/
def turn (x : Row) (r : Bool) := run (Pulse.drive x r) 63

theorem ordinary (x : Row) : turn x (run x 1 9)=run x 64 := by
  have e : Pulse.drive x (run x 1 9)=run x 1 := by
    funext i
    by_cases h : i=9
    · subst i;rfl
    rw [Pulse.drive,if_neg h]
    rfl
  rw [turn,e,← run_add]

/-- Right-facing packed input from site zero up. Its high 28 rays
are the phase-0 counter controller with both parities even. -/
def head (a : Bool) := 0x804e37c831fd28277aaaaaab0a7+1024*a.toNat
def program : Nat := 0x4c3e6a65edf35df0829e0e8a532700ae
def input (a : Bool) := (head a <<< 128) ||| program

/-- A window starting at -m before the first tick starts at 1-m
after it, so the site 9 report is bit m+8. -/
def patch (m w : Nat) (r : Bool) :=
  if (H w).testBit (m+8)=r then H w else H w ^^^ 2^(m+8)
def advance (m w : Nat) (r : Bool) := power 63 (patch m w r)
def next (a r : Bool) := advance 128 (input a) r
def last (a r s : Bool) := advance 64 (next a r) s

theorem drop (h : Strip x j w) (d : Nat) : Strip x (j+d) (w >>> d) := by
  intro i
  rw [Nat.testBit_shiftRight,← h]
  congr 1;omega

theorem driven {m : Nat} (h : Strip x (-↑m) w) (r : Bool) :
    Strip (Pulse.drive x r) (1-↑m) (patch m w r) := by
  have e := strip_after h 1
  rw [show -(m:Int)+↑(1:Nat)=1-m by omega] at e
  have bit (i : Nat) : Rule30.step x (1-m+i)=(H w).testBit i := e i
  intro i
  rw [Pulse.drive,bit,patch]
  by_cases l : i=m+8
  · subst i
    rw [if_pos (by omega)]
    cases f : (H w).testBit (m+8) <;> cases r <;>
      simp [Nat.testBit_xor,Nat.testBit_two_pow,f]
  rw [if_neg (by omega)]
  split
  · rfl
  simp [Nat.testBit_xor,Nat.testBit_two_pow,l,Ne.symm l]

theorem moved {m : Nat} (h : Strip x (-↑m) w) (r : Bool) :
    Strip (turn x r) (64-↑m) (advance m w r) := by
  have e := strip_after (driven h r) 63
  rwa [show 1-(m:Int)+↑(63:Nat)=64-m by omega] at e

private def Good (w : Nat) (q : State) :=
  w.testBit 9=decide (q.b≠0) ∧ w.testBit 10=decide (q.c≠0) ∧
  w.testBit 18=q.q ∧ (w.testBit 26 ^^ w.testBit 32)=decide (q.c<0) ∧
  (if w.testBit 10 then (if w.testBit 26 ^^ w.testBit 32 then -1 else 1) *
    (if w.testBit 18 then 1 else 2) else 0 : Int)=q.c ∧ Guard.Match w q.tag

private theorem correct (h : Strip x 0 w) (g : Good w q) : Reading x q := by
  have e (i : Nat) : x i=w.testBit i := by simpa only [Int.zero_add] using h i
  obtain ⟨a,b,c,d,s,r⟩ := g
  refine ⟨(e 9).trans a,(e 10).trans b,(e 18).trans c,?_,?_,report_word h r⟩
  · exact (congr (congrArg Bool.xor (e 26)) (e 32)).trans d
  unfold amount
  change (if x ↑(10:Nat) then (if x ↑(26:Nat) ^^ x ↑(32:Nat) then -1 else 1)
    * (if x ↑(18:Nat) then 1 else 2) else 0 : Int)=q.c
  rwa [e,e,e,e]

set_option maxRecDepth 4000

private theorem test1 (a : Bool) : Good (input a >>> 128) (initial a) := by
  unfold Good Guard.Match
  decide +revert +kernel

private theorem test2 (a r : Bool) : Good (next a r >>> 64) (middle a r) := by
  unfold Good Guard.Match
  decide +revert +kernel

private theorem test3 (a r s : Bool) : Good (last a r s) (finish a r s) := by
  unfold Good Guard.Match
  decide +revert +kernel

private def clear (m w : Nat) (r : Bool) :=
  ∀ i : Fin 63, (power i.val (patch m w r) >>> (m-1-i.val))%512≠167

private theorem clear1 (a r : Bool) : clear 128 (input a) r := by
  unfold clear
  decide +revert +kernel

private theorem clear2 (a r s : Bool) : clear 64 (next a r) s := by
  unfold clear
  decide +revert +kernel

private theorem quiet {m : Nat} {r : Bool} (h : Strip x (-↑m) w)
    (enough : 64≤m) (g : clear m w r) (t : Nat) (ht : t<63) :
    Report (run (Pulse.drive x r) t) 0 := by
  have e := drop (strip_after (driven h r) t) (m-1-t)
  rw [show 1-(m:Int)+↑t+↑(m-1-t:Nat)=0 by omega] at e
  apply Report.absent
  rw [alarm_word e]
  exact g ⟨t,ht⟩

variable {a : Bool}

theorem intermediate (h : Strip x (-128) (input a)) (r : Bool) :
    Strip (turn x r) (-64) (next a r) :=
  moved (m:=128) h r

theorem endpoint (h : Strip x (-128) (input a)) (r s : Bool) :
    Strip (turn (turn x r) s) 0 (last a r s) :=
  moved (m:=64) (intermediate h r) s

theorem measure (h : Strip x (-128) (input a)) (r s : Bool) :
    Reading x (initial a) ∧ Reading (turn x r) (middle a r) ∧
    Reading (turn (turn x r) s) (finish a r s) :=
  ⟨correct (drop h 128) (test1 a),
   correct (drop (intermediate h r) 64) (test2 a r),
   correct (endpoint h r s) (test3 a r s)⟩

theorem between (h : Strip x (-128) (input a)) (r s : Bool) (t : Nat) (ht : t<63) :
    Report (run (Pulse.drive x r) t) 0 ∧
    Report (run (Pulse.drive (turn x r) s) t) 0 :=
  ⟨quiet (m:=128) h (by decide) (clear1 a r) t ht,
   quiet (m:=64) (intermediate h r) (by decide) (clear2 a r s) t ht⟩

end Rule30.Double.Relay
