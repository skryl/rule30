import Rule30.CopperSoloReader

/-! Every completed station report has an actual singleton at the third high. The seven-tick readout completes before the next command, even with the fixed transport delay. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open Track.Latch.Bell (Lead)

def reports (x : Row) (P v : Word) (n : Nat) :=
  rings (observations x (pin (pulses P v))) n=true

def contact (P v : Word) (j : Nat) := time (table P) (Weave.input v) j

theorem enough (P v : Word) (j : Nat) :
    contact P v j+524294<contact P v (j+1) := by
  let p := table P
  let w := Weave.input v
  let q := plate p w
  have pl : 524288≤q.P := by
    have z : 524288 ∣ q.P := by
      rw [show q=plate p w from rfl,period]
      exact Nat.dvd_mul_left_of_dvd (Meter.divides (Meter.latchWide P)) _
    exact Nat.le_of_dvd (q.e.positive _) z
  have l : moment w j (hands p w j)+2≤moment w (j+1) (hands p w (j+1)) := by
    rw [moment,moment,hands,ForwardLoom.Spur.Walker.advance,TrackClock.margin]
    dsimp only
    have m := bounded j
    have := Nat.two_pow_pos (3*j)
    omega
  change q.P*moment w j (hands p w j)+1+524294<q.P*moment w (j+1) (hands p w (j+1))+1
  have z := Nat.mul_le_mul_left q.P l
  rw [Nat.mul_add] at z
  omega

variable {x : Row} {n : Nat}

theorem exact_report (t : Tuned P) (h : Emitter P v H) (a : Lead v)
    (g : Meter.Ready x (Meter.slot 0)) (n : Nat) :
    reports x P v n ↔ ∃m,n=epoch (pulses P v) (m+2) ∧ Slot P v true (marked P v m) := by
  rw [reports,Solo.exact (schedule h) g (primed t h a)]
  unfold pulses
  simp only [pair t h (read h).1]

theorem follows (t : Tuned P) (h : Emitter P v H) (a : Lead v)
    (g : Meter.Ready x (Meter.slot 0)) (z : reports x P v n) :
    H ∧ ∃j,Slot P v true j ∧ Slot P v false (j+20) ∧
      524288*n=524287+contact P v (j+20) ∧ 524288*n+7<contact P v (j+20+1) := by
  obtain ⟨m,rfl,e⟩ := (exact_report t h a g n).mp z
  have y := Rondo.next_tag (read h).1 e
  have p := Track.Latch.Bell.exact_date (schedule h) (m+2)
  unfold pulses at p
  rw [y.1] at p
  change 524288*epoch (pulses P v) (m+2)=524287+contact P v (marked P v m+20) at p
  refine ⟨Rondo.sound h e,marked P v m,e,Rondo.after e,p,?_⟩
  have z := enough P v (marked P v m+20)
  rw [p]
  omega

theorem at_half (t : Tuned P) (h : Emitter P v H) (a : Lead v)
    (g : Meter.Ready x (Meter.slot 0)) (z : Slot P v true j) :
    ∃n,524288*n=524287+contact P v (j+20) ∧ reports x P v n := by
  obtain ⟨u,w⟩ := read h
  have f : marked P v 0=0 := Nat.eq_zero_of_not_pos fun y =>
    w.2.2 0 (Nat.le_refl _) y (Track.Latch.Bell.start P a).1
  obtain ⟨m,d⟩ := u.cover j (by omega) ((Rondo.heads_at z 0 (by decide)).mpr (Or.inl rfl))
  have q : Slot P v true (marked P v m) := by rw [d];exact z
  refine ⟨epoch (pulses P v) (m+2),?_,(exact_report t h a g _).mpr ⟨m,rfl,q⟩⟩
  rw [Track.Latch.Bell.exact_date (schedule h),pulses,(Rondo.next_tag u q).1,d]
  rfl

end Rule30.Copper.Solo
