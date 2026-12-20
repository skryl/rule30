import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPort

/-!
An explicit periodic pad preimage ends with one 16-site trit and
blank stock. The first tick turns these sites into the ordinary
timing train for all lengths.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open Ruler (frame)
open Packet (Has trit evolve agree)
open Zero (Pending)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4900

def pad := 0x279ef
def trit2 := 0xe6c5
def tail : Nat → Nat → Bool
  | 0,i => if i<16 then trit2.testBit i else false
  | k+1,i => if i<20 then pad.testBit i else tail k (i-20)
def Pre (z : Row) (j : Int) (k : Nat) := ∀i : Nat, z (j+↑i)=tail k i

variable {z y : Row} {j : Int} {k : Nat} {w : Program}

theorem blank {i : Nat} (l : 20*k+16≤i) : tail k i=false := by
  induction k generalizing i with
  | zero => rw [tail,if_neg (by omega)]
  | succ k ih => rw [tail,if_neg (by omega)];exact ih (by omega)

theorem Pre.next (h : Pre z j (k+1)) : Pre z (j+20) k := by
  intro i
  rw [show j+20+↑i=j+↑(20+i:Nat) by omega,h,tail,if_neg (by omega),
      show 20+i-20=i by omega]

theorem Pre.first (h : Pre z j k) : Has z j 2 (if k=0 then 1 else 3) := by
  intro i r
  rw [h]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> cases k <;> simp only [tail, Nat.succ_ne_zero, if_false] <;> rfl

theorem Pre.endState (h : Pre z j 0) : Has (frame z 1) j 16 (trit.state 2) := by
  have q : Has z j 18 trit2 := by
    intro i r
    rw [h,tail]
    split
    · rfl
    rcases (show i=16 ∨ i=17 by omega) with rfl|rfl <;> rfl
  exact (Dial.advance (b:=16) q 1 (by decide)).replace (Nat.le_refl _) (by decide +kernel)

theorem Pre.block (h : Pre z j (k+1)) : Has (frame z 1) j 20 (Dial.bits (.op Weighted.pad)) := by
  have q : Has z j 20 pad := by
    intro i r
    rw [h,tail,if_pos r]
  have e := q.append (m:=2) (b:=if k=0 then 1 else 3) h.next.first
  have p := Dial.advance (b:=20) e 1 (by decide)
  apply p.replace (Nat.le_refl _)
  split <;> decide +kernel

theorem Pre.load (h : Pre z j k) (e : Agree y (frame z 1) j)
    (a : Tape y j w) : Start y (Dual.tap j k) 2 (Dial.pads k++w) := by
  induction k generalizing j w with
  | zero =>
    rw [show Dual.tap j 0=j by unfold Dual.tap;omega]
    refine ⟨a,?_⟩
    intro i r
    rw [e _ (by omega)]
    exact h.endState _ r
  | succ k ih =>
    have f : Tape y (j+20) (.op Weighted.pad::w) := by
      rw [Tape,show Dial.size (.op Weighted.pad)=20 by rfl,
          show j+20-↑(20:Nat)=j by omega]
      refine ⟨?_,a⟩
      intro i r
      rw [e _ (by omega)]
      exact h.block _ r
    have d := ih h.next (fun _ r=>e _ (by omega)) f
    rw [show Dual.tap j (k+1)=Dual.tap (j+20) k by unfold Dual.tap;omega,
      Dial.pads,←List.replicate_append_replicate,List.append_assoc]
    exact d

theorem Pre.pending (h : Pre z j k) (b : Border (frame z 1) j) :
    Pending (frame z 1) j (12*k) true := by
  let u := Guard.line (frame z 1) j 0
  have p := Guard.literal (frame z 1) j 0
  have s := h.load (y:=u) (fun _ r=>if_neg (by omega)) p
  have d := Start.skip (Dial.pads k) s
  have r := whole (Dial.pads k) s
  obtain ⟨f,g,w⟩ := Dial.padsScore k 2
  have e : Dual.tap j k-↑(20*k:Nat)=j := by unfold Dual.tap;omega
  rw [f,g,e] at r
  rw [f,g,w,e] at d
  have a := Guard.head p
  apply (Zero.pending (b:=true) ⟨r,a,d.reg⟩).east
  intro i l
  by_cases v : i<j
  · have q := (b (i-(j-24)).toNat (by omega)).symm.trans (a _ (by omega))
    rwa [show j-24+↑(i-(j-24)).toNat=i by omega] at q
  exact (if_neg v).symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
