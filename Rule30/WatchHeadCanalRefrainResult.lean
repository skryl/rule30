import Rule30.WatchHeadCanalRefrainHistory

/-! A later Siren copy is physically necessary in this installation.
The first mark is the initial bit. All launch observations are passive. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Watched.Control.Seven.Edge
open Sound
open Chime (Input key)

theorem result (a : Bool) :
    let x := (encode 0).row [a]
    let c := sender 0 a
    x=c.x ∧ Binary.Loaded c program ∧ x (c.tap 1)=a ∧
    (Watched.alarm.eventually x ↔ marked a) ∧
    (alarmBit.eventually x ↔ marked a) ∧
    (Failed x ↔ marked a) ∧
    (Rings x ↔ ¬marked a) := by
  dsimp only
  rw [installed,mark]
  refine ⟨rfl,loaded 0 a,(input 0 a).2,?_⟩
  cases a
  · exact ⟨iff_of_false (silent 0) (by decide),iff_of_false safeControl.safe.1 (by decide),
      iff_of_false safeControl.safe.2 (by decide),iff_of_true safeControl (by decide)⟩
  exact ⟨iff_of_true ⟨_,(first 0).1⟩ rfl,iff_of_true ⟨_,sound.first.1⟩ rfl,
    iff_of_true sound.failed rfl,iff_of_false (fun h => h.safe.2 sound.failed) (by decide)⟩

theorem bridge :
    let x := place 0 true
    let c := sender 0 true
    firstFour 0 85=key ∧ c.row 91 (c.tap 3)=true ∧
    nextFour 0 91=(true,false,false,true) ∧
    pins 0 (run x 2878)=key ∧
    Binary.parse c 4 (c.row 1439) 3 ([true,false]++Siren.flag)=true ∧
    Port.Clear x 121007 ∧ Port.sample x 121007=false ∧
    Break x 1573116 ∧
    (∀w : Input,(∀t<2878,history 0 w t=run x t) ∧ pins 0 (history 0 w 2878)=w ∧
      ((∃t,history 0 w (t+13) 0≠history 0 w t 0) ↔ w=key)) := by
  refine ⟨(writes 0).2.1,?_,(writes 0).2.2.2.1,physical 0,(launches 0).2.2.2,
    samples.1,samples.2,sound,fun w => ⟨fun _ l => if_pos l,literal 0 w,(decision w).2⟩⟩
  have a := (writes 0).2.2.1
  simp only [firstFour,Chime.key,Prod.mk.injEq] at a
  exact a.2.1

theorem beyond (k : Nat) :
    let c := sender 0 true
    let t := Binary.elapsed program [true] (1+4*k)
    (current true (1+4*k)).tape=(original true (4+4*k)).tape ∧
    Binary.parse c 4 (c.row t) (1+4*k) (List.replicate (k+1) Siren.flag).flatten=true :=
  ⟨(agrees (4*k)).1,train 0 k⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
