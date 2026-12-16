import Rule30.CouplerTriadSwitch
import Rule30.CompassQueueFlarePort

/-! The original two-tick Flare input also has a direct
one-bit readout seven ticks after the pair finishes. -/
namespace Rule30.Coupler.Triad
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge Field field locate)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {x : Row} {a : Int} {k : Nat}

theorem turn (h : Band x a 47 4 (standby 11)) :
    Ready (step x) a ∧ (Clear (step x) a ↔ word x a 4=8) := by
  constructor
  · have r := h.next (d:=false) (T:=scan 11) (by decide +kernel)
    rw [show back false=0 by rfl,Int.sub_zero] at r
    exact r.1
  have t : ∀v : Fin 16,(standby 11).testBit v.val=true →
      (Center.driven v.val (bit 46)%8=4 ↔ v.val=8) := by decide +kernel
  have w := Center.Masks.word_next x (a-1) 3
  rw [Int.sub_add_cancel,h.1 _ (by omega),show 47+(a-1-a)=46 by omega] at w
  rw [Clear,w]
  exact t ⟨word x a 4,short ..⟩ h.2

theorem armed (h : Armed x a) : Ready (step x) a ∧ Clear (step x) a := by
  have y : Band x a 47 4 (standby 11) := ⟨h.1,by rw [h.2];decide⟩
  exact ⟨(turn y).1,(turn y).2.mpr h.2⟩

theorem pair (h : Armed x a) (b : ∀j<k,¬low x a j) :
    High (step x) a (k+1) ↔ low x a k := by
  have g := h.before.mpr b
  have d := (h.hold g).prefix 11 (by decide)
  have z : Band (run x (11*(k+1))) a 47 4 (standby 11) := by
    rw [Nat.mul_succ,run_add]
    exact d.phase (by decide)
  have r := turn z
  have f : run (step x) (11*(k+1))=step (run x (11*(k+1))) := by
    change run (run x 1) _=_
    rw [←run_add,Nat.add_comm,run]
  rw [check (by rw [f];exact r.1),f,r.2,←h.test g];rfl

theorem compressed (h : Armed x a) :
    FirstHigh (step x) a (k+1) ↔ firstLow x a k := by
  constructor
  · intro e
    have z : ∀j<k,¬low x a j := by
      intro j l
      induction j using Nat.strongRecOn with
      | ind j ih =>
        exact fun d => e.2 (j+1) (by omega)
          ((pair h (k:=j) (fun m s => ih m s (by omega))).mpr d)
    exact ⟨(pair h z).mp e.1,z⟩
  intro e
  refine ⟨(pair h e.2).mpr e.1,?_⟩
  intro j l g
  cases j with
  | zero =>
    have y := armed h
    exact ((sample y.1).mp (by simpa [High,run] using g)) y.2
  | succ j => exact e.2 j (by omega) ((pair h (k:=j) (fun m s => e.2 m (by omega))).mp g)

theorem voltage (h : Armed x a) (b : ∀j<k,¬low x a j) :
    run x (11*k+18) (a-1)=true ↔ low x a k := by
  rw [←pair h b,High,show 11*k+18=1+(11*(k+1)+6) by omega,run_add]
  rfl

theorem pairedFirst {i : Int} (h : Armed x a) (s : i+15≤a)
    (l : (47-a+i)%13=1) (e : firstLow x a k) :
    ∃t : Nat,↑t=11*↑k+2*(a-i)+16 ∧ First x i t ∧ live (run x t) i := by
  obtain ⟨u,d,v,g⟩ := timed (armed h).1 s (by omega) ((compressed h).mpr e)
  refine ⟨1+u,by omega,⟨(TrackFront.shift v.1.1).mpr v.1,?_⟩,by rw [run_add];exact g⟩
  intro j y
  by_cases p : j<3
  · apply absent l
    intro m r
    rw [h.1.below _ _ (by omega)]
    congr 1;omega
  rw [show j=1+(j-1) by omega,TrackFront.shift (by omega)]
  exact v.2 _ (by omega)

end Rule30.Coupler.Triad
