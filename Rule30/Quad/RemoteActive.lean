import Rule30.Quad.RemoteReplay

/-!
At a replay location, the alarm marker is present, the answer enters
the next gate and its complement arrives in the following cycle. This
holds for every earlier write, at arbitrarily many replay locations
on the same orbit.
-/
namespace Rule30.Quad.Remote.Store
open Compact (processor Phase mark)
open Station (Ready)
open Center Center.Cycle Center.Masks Center.Reverse

private def prefix2 := Motion.words 2 1 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem checked (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 (mask 13 false b) prefix2 =
      ReturnMemory.outgoing b := by decide +revert +kernel

private theorem arrival {x : Row} {b : Bool} (h : Ready x processor b) :
    run x 2 1=b := by
  have q := h.left
  rw [←Station.fixed] at q
  let v := Adapter.entry (processor.driver.run (ReturnMemory.departing
    (Station.wire processor) processor.length))
  have z : Motion.Left x 0 (Motion.code (Motion.code v (Probe.expose.drop 2)) prefix2) := q
  have u := (z.execute (show 0<13 by decide) (Motion.restrict h.data (checked b))).2
  change Member (run x 2) 0 13 (mask 13 false b) at u
  have e : (word (run x 2) (0+1) 13).testBit 0=run x 2 1 := by
    simpa using word_bit (run x 2) (0+1) (show 0<13 by decide)
  unfold Member at u
  cases b <;> simp only [mask,if_true,if_false,Bool.false_eq_true,full_bit,
    decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide)
      (short _ _ _),Nat.testBit_xor,e] at u <;> simpa using u

private def select5 := Motion.words 5 21 0
private def status (b : Bool) :=
  zeroes 13 0 &&& (if b then full 13 ^^^ zeroes 13 1 else zeroes 13 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem select_ok (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 (status b) select5 =
      ReturnMemory.outgoing b := by decide +revert +kernel

structure Choice (x : Row) (b : Bool) : Prop where
  left : x 0=true
  center : x 1=false
  operand : x 2=(!b)
  answer : Rule30.step x 1=b

private theorem operand {x : Row} {b : Bool} (h : Ready x processor (!b)) :
    Choice (run x 5) b := by
  have q := h.left
  rw [←Station.fixed] at q
  let v := Adapter.entry (processor.driver.run (ReturnMemory.departing
    (Station.wire processor) processor.length))
  have z : Motion.Left x 0 (Motion.code (Motion.code v (Probe.expose.drop 5)) select5) := q
  have u := (z.execute (show 0<13 by decide) (Motion.restrict h.data (select_ok _))).2
  change Member (run x 5) 0 13 (status (!b)) at u
  have l : run x 5 0=true := (Probe.ready q h.data).2 5 (by decide)
  have e : (word (run x 5) (0+1) 13).testBit 0=run x 5 1 := by
    simpa using word_bit (run x 5) (0+1) (show 0<13 by decide)
  have f : (word (run x 5) (0+1) 13).testBit 1=run x 5 2 := by
    simpa using word_bit (run x 5) (0+1) (show 1<13 by decide)
  have pair : run x 5 1=false ∧ run x 5 2=(!b) := by
    cases b <;>
      simp only [Member,status,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_false,if_true,Nat.testBit_and,Bool.and_eq_true,full_bit,decide_eq_true (short _ _ _),
        zeroes_bit (show 0<13 by decide) (short _ _ _),
        zeroes_bit (show 1<13 by decide) (short _ _ _),Nat.testBit_xor,e,f] at u <;>
      simpa using u
  refine ⟨l,pair.1,pair.2,?_⟩
  change localRule (run x 5 0) (run x 5 1) (run x 5 2)=_
  rw [localRule,l,pair.1,pair.2]
  simp

structure Active (x : Row) (b : Bool) : Prop where
  marker : Phase x
  data : x 1=b
  gate : Rule30.step x 0=b
  returnBit : run x 239 1=(!b)
  choice : Choice (run x 242) b

theorem Active.alert {x : Row} {b : Bool} (h : Active x b) :
    Compact.alarm.fires x ↔ b=true := by
  rw [Compact.fires,h.data,and_iff_right h.marker]

variable {x y : Row} {a r n m i : Nat} {u : Stream}

theorem activity (s : State x a) (u : Stream) (i : Nat)
    (e : Same y (moment x u i) (-250)) : Active y (u i) := by
  obtain ⟨p,w⟩ := (live s u i).issued (u i)
  have h := p.finish w
  have z := arrival h.1
  have v : moment x u i 1=u i := by simp [moment,issue,Fresh.assign]
  have l : Phase y := by
    intro k hk
    rw [e _ (by omega)]
    exact p.marker k hk
  have b : y 1=u i := (e 1 (by decide)).trans v
  refine ⟨l,b,?_,?_,?_⟩
  · have lo : y 0=false := (l 0 (by decide)).trans (by decide)
    have a1 : y (-1)=false := (l 1 (by decide)).trans (by decide)
    change localRule (y (-1)) (y 0) (y 1)=_
    rw [localRule,a1,lo,b]
    simp
  · rw [←run_add] at z
    rw [(e.after 239) 1 (by decide)]
    exact z.trans (congrArg Bool.not v)
  have a0 := operand h.1
  rw [←run_add] at a0
  change Choice (run (moment x u i) 242) (moment x u i 1) at a0
  rw [v] at a0
  have r := e.after 242
  exact ⟨(r 0 (by decide)).trans a0.left,(r 1 (by decide)).trans a0.center,
    (r 2 (by decide)).trans a0.operand,((e.after 243) 1 (by decide)).trans a0.answer⟩

theorem batch (s : State x a) (b : ∀ j>↑r, x j=false)
    (u : Stream) (large : r+n*272+14≤m) :
    ∀ i<n, Active (replay x u n m i) (u i) :=
  fun _ hi => activity s u _ (window _ _ b hi large)

theorem ordinary_active (s : State x a) (b : ∀ j>↑r, x j=false)
    (large : r+n*272+14≤m) :
    ∀ i<n, Active (view (run x (2^m+tick i)) (↑(2^m:Nat))) (samples x i) := by
  have z : n*272≤2^m := by have := Nat.lt_two_pow_self (n:=m);omega
  intro i hi
  have q := batch s b (samples x) large i hi
  rwa [replay,ordinary,←run_add,show n*272+(2^m+tick i-n*272)=2^m+tick i by omega] at q

/-- Every finite initial segment can be observed together again at a
single position beyond any prescribed bound. The replay keeps the
stationary sampling interval of 272 ticks. -/
theorem unbounded (s : State x a) (b : ∀ j>↑r, x j=false) (n h : Nat) :
    ∃ d : Nat, h<d ∧ n*272<d ∧ ∀ i<n,
      Active (view (run x (d+tick i)) d) (run x (tick i) 1) := by
  let m := r+n*272+14+h
  have p : m<2^m := Nat.lt_two_pow_self
  refine ⟨2^m,by unfold m at *;omega,by unfold m at *;omega,?_⟩
  exact ordinary_active s b (by unfold m;omega)

end Rule30.Quad.Remote.Store
