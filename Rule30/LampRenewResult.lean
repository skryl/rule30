import Rule30.LampRenewStream

/-!
Fixed detectors for repeated, effective writes. The readout has no
temporal state. Time appears in the statements of correctness and
waiting bounds only.
-/
namespace Rule30.Quick.LampRenew

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {x : Nat}

theorem includes (h : Ready x) {t : Nat} (e : alarm (run (row x) t)) :
    Every.alarm (run (row x) t) := by
  obtain ⟨i,rfl,d⟩ := (reports h t).mp e
  rw [changes,Bool.and_eq_true,Bool.not_eq_true'] at d
  have a := (LampNand.relay (h.stable i) d.1).1
  change (word x i).testBit 3=true at a
  apply (Every.reports h _).mpr
  exact ⟨i,rfl,by rw [Every.switch,a,d.2];rfl⟩

/-- A listener joining at any tick sees a guaranteed overwrite,
followed by a rising transition on the very next switch. -/
theorem recurringPair (h : Ready x) (t : Nat) :
    ∃ r s, t≤r ∧ r<t+1216 ∧ s≤r+1200 ∧
      alarm (run (row x) r) ∧ Every.alarm (run (row x) r) ∧
      Overwrite (run (row x) r) ∧ Every.First (row x) (r+1) s ∧
      Every.Change (run (row x) s) ∧ run (row x) s 4=false ∧ run (row x) (s+8) 4=true := by
  obtain ⟨r,l,p,d,w⟩ := window h t
  have a := includes h d
  obtain ⟨s,f,n,c,b⟩ := Every.alternating h a
  rw [w.old] at b
  refine ⟨r,s,l,p,n,d,a,w,f,c,b,?_⟩
  rw [run_add,c.old,b]
  rfl

theorem standard (w : List Bool) (t : Nat) :
    ∃ r, t≤r ∧ r<t+1216 ∧ alarm (run (code.row w) r) ∧ Overwrite (run (code.row w) r) := by
  rw [encoded]
  exact window (ready w) t

/-- At the sharp waiting example the overwritten zero itself makes
the following instruction long. Restoring the old one at tick 64
alone suppresses the gate at 71 and advances the next start. -/
theorem sharpPhysical :
    let u := row 0x595d0e7b
    let v := run u 64
    let w := LampNand.flip v
    LampNand.lit.fires u ∧ (∀ t<56, ¬alarm (run u t)) ∧
    alarm (run u 56) ∧ Overwrite (run u 56) ∧
    v 4=false ∧ w 4=true ∧ Quick.alarm.fires (run u 71) ∧
    ¬Quick.alarm.fires (run w 7) ∧ ¬Pace.clocked.fires (run u 73) ∧
    Pace.clocked.fires (run w 9) ∧ Pace.clocked.fires (run u 81) := by
  obtain ⟨h,l,n,d,e⟩ := sharp
  have z := (reports h (8*7)).mpr ⟨7,rfl,d⟩
  have p := LampLoop.branch (h.stable 8) e
  have q := LampLoop.branch (b:=true) (LampLoop.flipped (h.stable 8)) (by decide +kernel)
  dsimp only
  refine ⟨(LampNand.one_iff h).mpr l,?_,z,sound h z,?_⟩
  · intro t b a
    obtain ⟨i,rfl,w⟩ := (reports h t).mp a
    exact Bool.noConfusion ((n ⟨i,by omega⟩).symm.trans w)
  rw [show 71=64+7 by decide,show 73=64+(1+8) by decide,show 81=64+(1+16) by decide,
    run_add _ 64 7,run_add _ 64 (1+8),run_add _ 64 (1+16),
    show 64=8*8 by decide,h.round,LampNand.flip_row]
  rw [p.source,q.source,p.alarm,q.alarm,p.timing 8 (by decide) (by decide),
      q.timing 8 (by decide) (by decide),p.timing 16 (by decide) (by decide)]
  decide

end Rule30.Quick.LampRenew
