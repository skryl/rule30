import Rule30.TrackLyricWestProbeTapsSystem

/-! The waiting phase takes both the terminal bit and the next
reset from actual local wires. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1700

variable {p : CTS.Program} {f g : Nat → Pair} {b v : Ferry.Chain}
  {d y : Line p} {N D T S j : Nat}

def waiting (v : Ferry.Chain) (y : Line p) (g : Nat → Pair) (D S j : Nat) :=
  System.wait (Ferry.flow v g D (D+j)) (driver y v g D S j)
def result (v : Ferry.Chain) (y : Line p) (g : Nat → Pair) (D S j : Nat) :=
  let q := driver y v g D S j
  if test g D (D+j) then System.off
  else if emit q false then .sample (Ferry.startAt (Ferry.flow v g D (D+j))) q
  else waiting v y g D S j

theorem waitingStep (v : Ferry.Chain) (y : Line p) (g : Nat → Pair) (D : Nat)
    (l : j<S) (z : Pair) (u r : Bool) :
    tick z u r (waiting v y g D S j)=result v y g D S (j+1) := by
  have h : Ferry.move none (Ferry.flow v g D (D+j))=Ferry.flow v g D (D+(j+1)) := by
    rw [←Nat.add_assoc,Ferry.flow,source,if_neg (by omega)]
  have k : driver y v g D S (j+1)=spin (driver y v g D S j)
      (contact (Ferry.flow v g D (D+(j+1)))) (Ferry.flow v g D (D+(j+1)) 0).live := by
    rw [driver,running,clip,clip,if_pos ⟨Nat.succ_pos _,l⟩,if_pos ⟨Nat.succ_pos _,l⟩]
    rfl
  have a : lit (Ferry.flow v g D (D+(j+1)) 0).core.now=test g D (D+(j+1)) := by
    rw [(Ferry.listen ..).2];rfl
  rw [waiting,tick,h,a,←k]
  rfl

theorem waits (e : process b d f N T=waiting v y g D S 0)
    (l : j≤S) (quiet : ∀i,0<i → i≤j → test g D (D+i)=false)
    (mute : ∀i,0<i → i≤j → emit (driver y v g D S i) false=false) :
    process b d f N (T+j)=waiting v y g D S j := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [←Nat.add_assoc,process,ih (by omega) (fun i p q => quiet i p (by omega))
      (fun i p q => mute i p (by omega)),waitingStep _ _ _ _ l,result,
      quiet _ (Nat.succ_pos _) (Nat.le_refl _),mute _ (Nat.succ_pos _) (Nat.le_refl _)]
    rfl

theorem branch (e : process b d f N T=waiting v y g D S 0)
    (l : 0<S) (quiet : ∀i,0<i → i<S → test g D (D+i)=false)
    (mute : ∀i,0<i → i<S → emit (driver y v g D S i) false=false) :
    process b d f N (T+S-1)≠.off ∧ process b d f N (T+S)=result v y g D S S := by
  have a := waits (j:=S-1) e (by omega) (fun i p q => quiet i p (by omega))
    (fun i p q => mute i p (by omega))
  rw [show T+S=T+(S-1)+1 by omega,Nat.add_sub_cancel,process,a,waitingStep _ _ _ _ (by omega),
    show S-1+1=S by omega]
  exact ⟨by intro h;contradiction,rfl⟩

theorem accepted (e : process b d f N T=waiting v y g D S 0)
    (l : 0<S) (positive : ∀i,test g D (D+i)=true ↔ i=S)
    (mute : ∀i,0<i → i<S → emit (driver y v g D S i) false=false) :
    ring b d f N (T+S) := by
  obtain ⟨a,q⟩ := branch e l
    (fun i _ h => Bool.eq_false_iff.mpr (mt (positive i).mp (Nat.ne_of_lt h))) mute
  exact ⟨by omega,a,by rw [q,result,if_pos ((positive _).mpr rfl)]⟩

theorem opened (e : process b d f N T=waiting v y g D S 0)
    (l : 0<S) (quiet : ∀i,test g D (D+i)=false)
    (atStart : ∀i,emit (driver y v g D S i) false=true ↔ i=S) :
    process b d f N (T+S)=
      .sample (Ferry.startAt (Ferry.flow v g D (D+S))) (driver y v g D S S) := by
  obtain ⟨_,q⟩ := branch e l (fun i _ _ => quiet i)
    (fun i _ h => Bool.eq_false_iff.mpr (mt (atStart i).mp (Nat.ne_of_lt h)))
  rw [q,result,quiet,if_neg (by decide),if_pos ((atStart _).mpr rfl)]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
