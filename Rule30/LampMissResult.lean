import Rule30.LampMissPulse
import Rule30.LampMissSocket

/-!
Both polarities of a newly generated command recur on a single
unedited trajectory. The enable test omits its input cell. Each
accepted bit sets the next alarm and the interval to the following
instruction. All later low alarms arise this way.
-/
namespace Rule30.Quick.LampMiss
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- The write is on an enabled row and changes the bit in site five.
It can be recognized by comparing this one cell on the preceding
row. The two stationary output detectors use no such history. -/
def Edge (u : Row) (d : Nat) (b : Bool) :=
  1≤d ∧ run u (d-1) 5=(!b) ∧ run u d 5=b ∧ enabled (run u d)

def wait (b : Bool) : Nat := if b then 150 else 55

variable {x d t : Nat} {b : Bool}

theorem again (h : Ready x) (b : Bool) (n : Nat) :
    ∃ i, n≤i ∧ i≤n+wait b ∧ event b (word x i)=true := by
  cases b
  · exact recurring h n
  obtain ⟨i,l,g,r⟩ := LampNand.recurring false h (n+1)
  change i≤n+1+150 at g
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  exact ⟨j,by omega,show j≤n+150 by omega,
    (rising (h.stable _)).mpr ((LampNand.zero_iff _).mp r)⟩

theorem edge (h : Ready x) (n : Nat) (e : event b (word x n)=true) :
    ∃ k, slot k ∧ Write (run (row x) (8*n)) k b ∧ Edge (row x) (8*n+k) b := by
  let k := pick b (word x n)
  have a : Write (row (word x n)) k b := selected (h.stable _) e
  have l : 1≤k := by have z := a.time;unfold slot at z;omega
  refine ⟨k,a.time,by rw [h.round];exact a,?_⟩
  unfold Edge
  rw [show 8*n+k-1=8*n+(k-1) by omega,run_add,run_add (row x) (8*n),h.round]
  exact ⟨by omega,a.old,a.newBit,k,a.test (h.stable _)⟩

/-- Opportunities with a real rising edge recur in every 1,212
ordinary ticks. Those with a falling edge recur in every 452 ticks. -/
theorem window (h : Ready x) (b : Bool) (n : Nat) :
    ∃ j, n≤j ∧ j<n+8*wait b+12 ∧ Edge (row x) j b := by
  obtain ⟨i,l,m,e⟩ := again h b ((n+6)/8)
  obtain ⟨k,s,_,q⟩ := edge h i e
  unfold slot at s
  exact ⟨8*i+k,by omega,by omega,q⟩

/-- The unedited output together with both possible diagnostic
inputs. The enable test remains true on either copy. -/
theorem accepts (h : Ready x) (p : enabled (run (row x) d)) :
    ∃ k, slot k ∧ d%8=k ∧
      Output (run (row x) (d+(7-k))) (run (row x) d 5=true) ∧
      ∀ a, socket (LampTwice.set (run (row x) d) a) k ∧
        Output (probe (run (row x) d) k a) (a=true) := by
  obtain ⟨k,w⟩ := p
  obtain ⟨r,f⟩ := sound h w
  have c := f (run (row x) d 5)
  rw [probe,LampTwice.unchanged,←run_add] at c
  exact ⟨k,w.1,r,c,fun a => ⟨(independent _ _ _).mpr w,f a⟩⟩

/-- The value already present on the orbit determines the alarm.
The phase k is recognized from the same row as this value. -/
theorem output (h : Ready x) (p : socket (run (row x) d) t) :
    alarm.fires (run (row x) (d+(15-t))) ↔ run (row x) d 5=true := by
  have c := ((sound h p).2 (run (row x) d 5)).alarm
  have l := p.1
  unfold slot at l
  rw [probe,LampTwice.unchanged,←run_add,←run_add,show d+(7-t+8)=d+(15-t) by omega] at c
  exact c

theorem allHits (h : Ready x) (j : Nat) (l : 15≤j) :
    alarm.fires (run (row x) j) ↔
      ∃ d t, j=d+(15-t) ∧ socket (run (row x) d) t ∧ Edge (row x) d true := by
  constructor
  · intro p
    obtain ⟨i,a,e⟩ := (h.reports _).mp p
    obtain ⟨n,rfl⟩ : ∃ n, i=n+1 := ⟨i-1,by omega⟩
    obtain ⟨k,s,w,q⟩ := edge h n ((rising (h.stable _)).mpr e)
    unfold slot at s
    refine ⟨8*n+k,k,by omega,?_,q⟩
    rw [run_add,h.round]
    rw [h.round] at w
    exact w.test (h.stable _)
  rintro ⟨d,t,rfl,w,q⟩
  exact (output h w).mpr q.2.2.1

/-- Even the comparison copies return to the same family of recurrent
computations. The actual input is the value already on site five. -/
theorem returns (h : Ready x) (p : socket (run (row x) d) t) (a : Bool) :
    ∃ y, run (LampTwice.set (run (row x) d) a) (8-t)=row y ∧
      Pace.Active y ∧ mark y=a ∧
      ∀ b n, ∃ j, n≤j ∧ j<n+8*wait b+12 ∧ Edge (row y) j b := by
  have s := p.1
  have l : t≤7 := by unfold slot at s;omega
  have k := (sound h p).1
  obtain ⟨i,rfl⟩ : ∃ i, d=8*i+t := ⟨d/8,by omega⟩
  rw [run_add,h.round] at p ⊢
  have w := ((test (h.stable _) s).mp p) a
  obtain ⟨y,r,c⟩ := rejoin (h.stable _) s a w.gateHigh
  have z := ((LampTwice.output w.gateHigh r c).alarm).symm.trans w.alarm
  refine ⟨y,?_,c,?_,window c.1⟩
  · rw [show 8-t=7-t+1 by omega,run]
    exact r
  cases q : mark y <;> cases a <;> simp [q] at z ⊢

end Rule30.Quick.LampMiss
