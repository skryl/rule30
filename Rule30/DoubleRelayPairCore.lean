import Rule30.DoubleRelay

/-!
A unit versus two units of C. The two launches have identical
zero flags and differ only at site 18, the C parity tap. The first
debit can take C to zero and thereby disable the second debit.
-/
namespace Rule30.Double.Relay.Pair
open Rotor.Front.Pair.Compass
open Switch (Strip)

def initial (a : Bool) : State := ⟨0,0,1+(a.toNat:Int)⟩
def middle (a r : Bool) : State := ⟨15,0,(initial a).c-r.toNat⟩
def finish (a r s : Bool) : State := ⟨14,-1,(middle a r).c-s.toNat⟩

def head (a : Bool) := Relay.head true + 2^18 * (!a).toNat
def program : Nat := 0x1b1eafa5f5d99d5d98ef27d75f2c4344
def input (a : Bool) := (head a <<< 128) ||| program
def next (a r : Bool) := advance 128 (input a) r
def last (a r s : Bool) := advance 64 (next a r) s

/-- All three command rows use these same four sites. -/
def amount (x : Row) : Int :=
  if x 10 then (if x 11 ^^ x 56 then -1 else 1) * (if x 18 then 1 else 2) else 0

structure Reading (x : Row) (q : State) : Prop where
  report : Report x q.tag
  nonzero : x 10=decide (q.c≠0)
  parity : x 18=q.q
  exact : amount x=q.c

private def Good (w : Nat) (q : State) :=
  Guard.Match w q.tag ∧ w.testBit 10=decide (q.c≠0) ∧ w.testBit 18=q.q ∧
  (if w.testBit 10 then (if w.testBit 11 ^^ w.testBit 56 then -1 else 1) *
    (if w.testBit 18 then 1 else 2) else 0 : Int)=q.c

variable {x : Row} {q : State} {w : Nat} {a : Bool}

private theorem correct (h : Strip x 0 w) (g : Good w q) : Reading x q := by
  have e (i : Nat) : x i=w.testBit i := by simpa only [Int.zero_add] using h i
  obtain ⟨p,b,c,d⟩ := g
  refine ⟨report_word h p,(e 10).trans b,(e 18).trans c,?_⟩
  rw [amount,show x 10=w.testBit 10 from e 10,show x 11=w.testBit 11 from e 11,
    show x 56=w.testBit 56 from e 56,show x 18=w.testBit 18 from e 18]
  exact d

theorem Reading.gate (h : Reading x q) (hb : q.b=0) :
    run x 1 9=decide (q.c≠0) := by
  obtain ⟨e,g⟩ := h.report.enabled (fun u => (State.tag_eq_zero _ |>.mp u).1 hb)
  have p : x 9=false := by
    rw [← State.tag_b,← g] at hb
    cases u : x 9 <;> cases v : x 10 <;> simp [flags,u,v] at hb ⊢
  change Rule30.step x 9=_
  rw [(Double.gate e).1,p,h.nonzero,Bool.false_or]

private def clear (m w : Nat) (r : Bool) :=
  ∀ i : Fin 63, (power i.val (patch m w r) >>> (m-1-i.val))%512≠167

set_option maxRecDepth 4000

private theorem check (a r s : Bool) :
    Good (input a >>> 128) (initial a) ∧ Good (next a r >>> 64) (middle a r) ∧
    Good (last a r s) (finish a r s) ∧ clear 128 (input a) r ∧ clear 64 (next a r) s := by
  unfold Good Guard.Match clear
  decide +revert +kernel

theorem measure (h : Strip x (-128) (input a)) (r s : Bool) :
    Reading x (initial a) ∧ Reading (turn x r) (middle a r) ∧
    Reading (turn (turn x r) s) (finish a r s) := by
  have k : Strip (turn x r) (-64) (next a r) := moved (m:=128) h r
  obtain ⟨u,v,z,_⟩ := check a r s
  exact ⟨correct (drop h 128) u,correct (drop k 64) v,correct (moved (m:=64) k s) z⟩

private theorem quiet {m : Nat} {r : Bool} (h : Strip x (-↑m) w)
    (enough : 64≤m) (g : clear m w r) (t : Nat) (ht : t<63) :
    Report (run (Pulse.drive x r) t) 0 := by
  have e := drop (strip_after (driven h r) t) (m-1-t)
  rw [show 1-(m:Int)+↑t+↑(m-1-t:Nat)=0 by omega] at e
  apply Report.absent
  rw [alarm_word e]
  exact g ⟨t,ht⟩

theorem between (h : Strip x (-128) (input a)) (r s : Bool) (t : Nat) (ht : t<63) :
    Report (run (Pulse.drive x r) t) 0 ∧
    Report (run (Pulse.drive (turn x r) s) t) 0 := by
  obtain ⟨_,_,_,p,b⟩ := check a r s
  exact ⟨quiet (m:=128) h (by decide) p t ht,
    quiet (m:=64) (moved (m:=128) h r) (by decide) b t ht⟩

/-- The first gate changes the next gate when there is one unit left.
The last zero decision detects whether the sum of debits equals the
initial C. -/
theorem control (h : Strip x (-128) (input a)) (r s : Bool) :
    let y := turn x r
    let z := turn y s
    run x 1 9=true ∧ amount x=1+(a.toNat:Int) ∧ amount y=amount x-r.toNat ∧
    run y 1 9=(a || !r) ∧ amount z=amount y-s.toNat ∧
    (both.fires y ↔ a=false ∧ r=true) ∧
    (signal z=2 ↔ (r.toNat:Int)+s.toNat=amount x) := by
  obtain ⟨u,v,w⟩ := measure h r s
  dsimp only
  rw [u.gate rfl,v.gate rfl,u.exact,v.exact,w.exact,both.signal,v.report.1,w.report.1]
  cases a <;> cases r <;> cases s <;> decide

/-- Only the first answer is prescribed. The second update and its
input test run ordinarily. -/
theorem recycle (h : Strip x (-128) (input a)) (r : Bool) :
    let y := turn x r
    run y 1 9=(a || !r) ∧
    amount (run y 64)=amount y-(decide (amount y≠0)).toNat := by
  let y := turn x r
  obtain ⟨_,_,_,g,k,_⟩ := control h r (run y 1 9)
  have b := (measure h r false).2.1
  have t : run y 1 9=decide (amount y≠0) := by
    rw [show amount y=(middle a r).c from b.exact]
    exact b.gate rfl
  dsimp only
  refine ⟨g,?_⟩
  rw [← ordinary]
  exact k.trans (by rw [t])

end Rule30.Double.Relay.Pair
