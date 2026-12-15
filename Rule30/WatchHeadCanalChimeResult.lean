import Rule30.WatchHeadCanalChimeHistory
import Rule30.WatchHeadCanalChimeSource

/-! An actual one-command write of 0110 and a phase-sensitive
oscillator response. The all-sixteen result varies the physical
assignment only at tick 170. The raw parser is an observer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
open Watched.Control.Seven.Edge
open Sound

theorem firstParse (n u : Nat) :
    let q := sender n true
    Binary.parse q 4 (q.row u) 1 flag=true ↔ u%1024=85 := by
  dsimp only
  rw [Binary.parse,Fast.Clock.test]
  have p : 2^Binary.bits (sender n true) 4 1 flag=1024 := by
    change 2^(1+(max ((9:Nat).log2+1*(4-1)) flag.length + 3))=1024
    have lo : 3≤Nat.log2 9 := (Nat.le_log2 (by decide)).mpr (by decide)
    have hi : Nat.log2 9<4 := (Nat.log2_lt (by decide)).mpr (by decide)
    rw [show Nat.log2 9=3 by omega]
    decide +kernel
  rw [p]
  change (9+u)%1024=94 ↔ _
  omega

theorem issue (n : Nat) :
    let q := sender n true
    Binary.Report q shape 0 0 0 ∧
    (∀d,Binary.Move q shape (q.row 0) d ↔ d=85) ∧
    (∀u<85,Binary.parse q 4 (q.row u) 1 flag≠true) ∧
    (∀j v,Binary.parse q 4 (q.row 85) j v=true ↔ 1=j ∧ v=flag) ∧
    (q.row 85 (q.tap 2),q.row 85 (q.tap 3),q.row 85 (q.tap 4),q.row 85 (q.tap 5))=key ∧
    (∀d,Binary.Move q shape (q.row 85) d ↔ d=6) ∧
    (∀j v,Binary.parse q 4 (q.row 91) j v=true ↔ 2=j ∧ v=tail) ∧
    (q.row 91 (q.tap 3)=true ∧ q.row 91 (q.tap 4)=true) :=
  ⟨(report n true).mpr rfl,launch n,
    fun u h p => by have e := (firstParse n u).mp p;omega,
    tape n,output n,pop n,raised n,both n⟩

theorem writes :
    Break (board 0 true) 1169 ∧ Port.Clear (board 0 true) 88 ∧
    Port.sample (board 0 true) 88=false ∧ Rings (board 0 false) ∧
    (∀w, (∀t<170,history 0 w t=run (board 0 true) t) ∧
      pins 0 (history 0 w 170)=w ∧
      ((∃t,alarmBit.fires (history 0 w t)) ↔ w=key) ∧
      ((∃t,history 0 w (t+13) 0≠history 0 w t 0) ↔ w=key)) ∧
    (∀i : Int,i=212 ∨ i=210 → ∀t,face (delayed 0 i t)=beat t) :=
  ⟨sound,samples.1,samples.2,controls.1.2.2,
    fun w => ⟨common 0 w,assigned 0 w,decision w⟩,late 0⟩

theorem result (a : Bool) :
    let x := board 0 a
    (marked a ↔ Binary.Report (sender 0 a) shape 0 0 0) ∧
    (alarmBit.eventually x ↔ marked a) ∧ (Failed x ↔ marked a) ∧
    (Rings x ↔ ¬marked a) := by
  refine ⟨(tag a).trans (report 0 a).symm,?_⟩
  rw [tag];cases a
  · have r := controls.1.2.2
    exact ⟨iff_of_false r.safe.1 (by decide),iff_of_false r.safe.2 (by decide),
      iff_of_true r (by decide)⟩
  exact ⟨iff_of_true ⟨_,sound.first.1⟩ rfl,iff_of_true sound.failed rfl,
    iff_of_false (fun h => h.safe.2 sound.failed) (by decide)⟩

theorem distinct :
    board 0 true 40=true ∧ damage 0 40=false ∧
    board 0 true 41=true ∧ alterTop 0 41=false ∧
    Break (alterTop 0) 1169 := by
  have h := stillSends 0
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact Sound.failure (by rw [topEdit];exact lower _ _ _) h (by decide) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
