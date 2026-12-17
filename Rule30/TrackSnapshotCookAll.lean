import Rule30.TrackSnapshotCook
import Rule30.TrackSnapshotCookTable

/-! All spatial words through length 14 and all temporal words through
length 15 occur on the isolated one. On every padded eight-rule seed
they therefore recur with one common positive translation period. -/
namespace Rule30.TrackSnapshotCook
open Cook (Axis Marker)
open TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def last : Axis → Nat
  | .space => 491
  | .time => 739

def Short (m : Marker) := m.word.length≤Mask.width m.axis

variable {m : Marker}

theorem samples (h : Short m) :
    ∃ (t : Nat) (i : Int), t≤last m.axis ∧ (-800:Int)+↑t≤i ∧ i<(224:Int)+↑t ∧
      m.present single t i := by
  have cert (a : Axis) : ∃r,Mask.sweep a 0 r=Mask.full a ∧ r.length=last a+1 := by
    cases a with
    | space => exact ⟨Mask.spaceRays,Mask.spaceFull,Mask.spaceLength⟩
    | time => exact ⟨Mask.timeRays,Mask.timeFull,Mask.timeLength⟩
  obtain ⟨r,v,n⟩ := cert m.axis
  obtain ⟨t,i,l,u,b⟩ := Mask.complete m h r v
  exact ⟨t,i,by omega,u,b⟩

theorem small (h : Short m) : m.word.length≤15 ∧ last m.axis≤739 := by
  have a : Mask.width m.axis≤15 ∧ last m.axis≤739 := by cases m.axis <;> decide
  exact ⟨Nat.le_trans h a.1,a.2⟩

variable (p : CTS.Program) (w : Word)

theorem padded (b : 8≤p.size) (h : Short m) :
    ∃ (t : Nat) (i : Int), t≤last m.axis ∧ Width.west p w-800+↑t≤i ∧
      m.present ((Width.code p).row w) t i := by
  obtain ⟨t,i,a,l,v,z⟩ := samples h
  obtain ⟨u,r⟩ := small h
  exact ⟨t,Width.west p w+i,a,by omega,window p w b z (by omega)⟩

/-- A common period is chosen before the marker. Every indicated
word reappears with the same displacement in space and time. -/
theorem simultaneous (b : 8≤p.size) :
    ∃ q : Nat, 0<q ∧ ∀ m : Marker, Short m →
      ∃ (t : Nat) (i : Int), t≤last m.axis ∧ ∀ n : Nat,
        m.present ((Width.code p).row w) (t+q*n) (i+↑(q*n:Nat)) := by
  obtain ⟨q,g,f⟩ := returns p w (Width.west p w-815)
  refine ⟨q,g,fun m h => ?_⟩
  obtain ⟨t,i,a,l,z⟩ := padded p w b h
  refine ⟨t,i,a,fun n => ?_⟩
  induction n with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Int.ofNat_zero,Int.add_zero] using z
  | succ n ih =>
    intro k
    have v := (small h).1
    have u := m.short k
    let j := i+↑(m.dx k)-↑(t+m.dt k:Nat)
    have e := f (t+q*n+m.dt k) (by omega) j (by unfold j;omega)
    unfold Ruler.frame at e
    rw [show j+↑(t+q*n+m.dt k+q:Nat)=i+↑(q*(n+1):Nat)+↑(m.dx k) by
          unfold j;rw [Nat.mul_succ];omega,
        show j+↑(t+q*n+m.dt k:Nat)=i+↑(q*n:Nat)+↑(m.dx k) by unfold j;omega,
        show t+q*n+m.dt k+q=t+q*(n+1)+m.dt k by rw [Nat.mul_succ];omega] at e
    exact e.trans (ih k)

theorem allWords (b : 8≤p.size) (h : Short m) :
    Often m ((Width.code p).row w) := by
  obtain ⟨_,_,_,_,e⟩ := padded p w b h
  exact late p w e

end Rule30.TrackSnapshotCook
