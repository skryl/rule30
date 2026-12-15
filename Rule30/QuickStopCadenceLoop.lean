import Rule30.QuickStopCadence

/-! Two recurrent configurations share the head schedule. The
value at site 27 distinguishes one queued pair from two. Both return
after 22 ticks, even for an arbitrary eastern continuation. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word)

def Loop (x : Row) (extra : Bool) := Neutral x ∧ operand x=(if extra then 79 else 42)

variable {x : Row} {c : Cfg} {b : Bool}

theorem Loop.back (a : Loop x b) : Loop (run x 22) b := by
  refine ⟨a.1.returned 2,?_⟩
  rw [show 22=11+11 by decide,run_add,(a.1.returned 1).toggle.2,a.1.toggle.2,a.2]
  cases b <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 15000000 in
private theorem signals : ∀ j : Fin (state false).size,∀ i : Fin 8,
    let z := (state false).get j.val + 34359738368*i.val
    (forward z 3).testBit 30=false ∧ (forward z 8).testBit 29=true ∧
    (forward z 3).testBit 26=decide (sample z=79) ∧
    (forward z 8).testBit 26=decide (sample z=79) := by
  decide +kernel

theorem Loop.pins (a : Loop x b) :
    (run x 3 31=false ∧ run x 8 30=true) ∧ run x 3 27=b ∧ run x 8 27=b := by
  obtain ⟨z,v,l⟩ := Upper.witness x 38
  obtain ⟨j,m⟩ := a.1.2
  change low x%2^35=(state false).get j.val at m
  rw [v.equal (by decide) (by decide)] at m
  have h := signals j ⟨z/34359738368,by omega⟩
  dsimp only at h
  rw [←m,show z%2^35+34359738368*(z/34359738368)=z by omega,
    ←v.read (by decide),a.2] at h
  have u := forward_pin a.1.primed v 3 (by decide)
  have w := forward_pin a.1.primed v 8 (by decide)
  refine ⟨⟨(u 30 (by decide)).trans h.1,(w 29 (by decide)).trans h.2.1⟩,?_,?_⟩
  · exact (u 26 (by decide)).trans (h.2.2.1.trans (by cases b <;> decide))
  exact (w 26 (by decide)).trans (h.2.2.2.trans (by cases b <;> decide))

theorem Loop.read (a : Loop x b) (p : Bool) :
    let y := port (cyclicState p b) x
    head y=p ∧ more y=b ∧ empty y=false := by
  simp only [head,more,pace a.1.primed,test a.1.primed,a.1.running.1]
  cases p
  · exact ⟨a.pins.1.1,a.pins.2.1,rfl⟩
  exact ⟨a.pins.1.2,a.pins.2.2,rfl⟩

theorem transition (p b : Bool) :
    CTS.next (cyclicState p b)=cyclicState (!p) b ∧
    (cyclicState p b).tape.headD false=p ∧
    phase (cyclicState p b)=p ∧ ¬CTS.halted (cyclicState p b) := by
  cases p <;> cases b <;> exact ⟨rfl,rfl,rfl,by simp [CTS.halted,cyclicState,Triplet.config,codeword]⟩

end Rule30.Quick.Stop.Free.Port.Cadence
