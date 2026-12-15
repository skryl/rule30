import Rule30.TwoExpandSignalRedirect

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

theorem exchange (f : Nat → Bool) (s : Switch) (n k : Nat)
    (h : Live x 0 true (chain s (program f n k))) :
    ∃ j, 177*j+lead (value f n)=177*(n+1) ∧ run x (177*j) (-3)=true ∧
      ∀ t, let z := run (change (run x (177*j))) t
           (alarm.fires z ↔
             (177*j+t=177*(n+1) ∧ value f n=true) ∨
             (177*j+t=177*(n+1)+177*179+179*(k+1) ∧ value f n=false)) ∧
           (bell.fires z ↔ Rings (s.value (value f n)) (time s (program f n k)) (177*j+t)) := by
  obtain ⟨j,d,v,u⟩ := before f s n k h
  refine ⟨j,d,v,?_⟩
  intro t
  dsimp only
  obtain ⟨p,g⟩ := broadcast _ _ u t
  rw [suffix_date] at p
  rw [suffix_bit] at g
  have a : time s (program f n k)=177*j+time s (residual (value f n) k) := by
    rw [time,time,duration,suffix_time,duet_time];omega
  rw [p,g,a]
  constructor
  · have r : t=lead (value f n) ↔ 177*j+t=177*(n+1) := by omega
    have l : t=lead (value f n)+177*179+179*(k+1) ↔
        177*j+t=177*(n+1)+177*179+179*(k+1) := by omega
    rw [r,l]
  simp [Rings,show 177*j+t-(177*j+time s (residual (value f n) k))=
    t-time s (residual (value f n) k) by omega]

end Stop

end Rule30.Two.Expand.Signal
