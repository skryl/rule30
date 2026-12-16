import Rule30.CyclicScanCanal

/-! Seventeen predecessor ticks cost at most four links.
Pairing these bounds preserves the phase and parity for the Meter.
Every short synchronizing word is checked against every initial pair. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

variable {b : Int} {x : Row}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem group (h : Lower (run x 17) b 4) : Lower x (b-164) 4 := by
  have h0 : Field (run x 17) b 17 0 := fun i _ => h.phase (by decide : 4%13=17%13) i
  have h1 : Field (run x 16) b 16 8 :=
    Field.rewind (p:=16) (k:=0) (d:=8) h0 (by decide +kernel)
  have h2 : Field (run x 15) b 15 35 :=
    Field.rewind (p:=15) (k:=8) (d:=27) h1 (by decide +kernel)
  have h3 : Field (run x 14) b 14 40 :=
    Field.rewind (p:=14) (k:=35) (d:=5) h2 (by decide +kernel)
  have h4 : Field (run x 13) b 13 47 :=
    Field.rewind (p:=13) (k:=40) (d:=7) h3 (by decide +kernel)
  have h5 : Field (run x 12) b 12 60 :=
    Field.rewind (p:=12) (k:=47) (d:=13) h4 (by decide +kernel)
  have h6 : Field (run x 11) b 11 70 :=
    Field.rewind (p:=11) (k:=60) (d:=10) h5 (by decide +kernel)
  have h7 : Field (run x 10) b 10 75 :=
    Field.rewind (p:=10) (k:=70) (d:=5) h6 (by decide +kernel)
  have h8 : Field (run x 9) b 9 86 :=
    Field.rewind (p:=9) (k:=75) (d:=11) h7 (by decide +kernel)
  have h9 : Field (run x 8) b 8 91 :=
    Field.rewind (p:=8) (k:=86) (d:=5) h8 (by decide +kernel)
  have h10 : Field (run x 7) b 7 108 :=
    Field.rewind (p:=7) (k:=91) (d:=17) h9 (by decide +kernel)
  have h11 : Field (run x 6) b 6 114 :=
    Field.rewind (p:=6) (k:=108) (d:=6) h10 (by decide +kernel)
  have h12 : Field (run x 5) b 5 119 :=
    Field.rewind (p:=5) (k:=114) (d:=5) h11 (by decide +kernel)
  have h13 : Field (run x 4) b 4 126 :=
    Field.rewind (p:=4) (k:=119) (d:=7) h12 (by decide +kernel)
  have h14 : Field (run x 3) b 3 132 :=
    Field.rewind (p:=3) (k:=126) (d:=6) h13 (by decide +kernel)
  have h15 : Field (run x 2) b 2 141 :=
    Field.rewind (p:=2) (k:=132) (d:=9) h14 (by decide +kernel)
  have h16 : Field (run x 1) b 1 149 :=
    Field.rewind (p:=1) (k:=141) (d:=8) h15 (by decide +kernel)
  have h17 : Field (run x 0) b 0 158 :=
    Field.rewind (p:=0) (k:=149) (d:=9) h16 (by decide +kernel)
  intro i
  rw [show b-164-↑i=b-↑(i+41+41+41+41:Nat) by omega]
  exact (h17 _ (by omega)).trans (by rw [ground,skew,skew,skew,skew];rfl)

theorem rewind (s : Nat) (h : Lower (run x s) b 4) :
    Lower x (b-41*↑(s%17+4*(s/17):Nat)) 4 := by
  induction s using Nat.strongRecOn generalizing b with
  | ind s ih =>
    by_cases l : s<17
    · cases s with
      | zero => simpa using h
      | succ k =>
        have a := ih k (by omega) (one h)
        rw [show b-41*↑((k+1)%17+4*((k+1)/17):Nat)=b-41-41*↑(k%17+4*(k/17):Nat) by omega]
        exact a
    rw [show s=s-17+17 by omega,run_add] at h
    have f := ih (s-17) (by omega) (group h)
    rw [show b-41*↑(s%17+4*(s/17):Nat)=
        b-164-41*↑((s-17)%17+4*((s-17)/17):Nat) by omega]
    exact f

end Rule30.CyclicScan.Canal
