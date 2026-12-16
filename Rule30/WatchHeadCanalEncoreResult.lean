import Rule30.WatchHeadCanalEncoreHistory

/-! Same sender, taps, timing and western field. The logical first
flag is present in both computations. A literal test on its four
moving cells misses in one, yet both have a necessary literal copy. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Watched.Control.Seven.Edge
open Sound
open Chime (Input key)

variable (m : Bool)

theorem result (a : Bool) :
    let x := (encode 0 m).row [a]
    let c := sender m a
    x=c.x ∧ Binary.Loaded c program ∧ x (c.tap 1)=a ∧
    (Binary.Report c [1,4] 1 1 0 ↔ marked a) ∧
    (Watched.alarm.eventually x ↔ marked a) ∧
    (alarmBit.eventually x ↔ marked a) ∧
    (Failed x ↔ marked a) ∧
    (Rings x ↔ ¬marked a) := by
  dsimp only
  rw [installed,mark]
  refine ⟨rfl,loaded m a,(input m a).2,report m a,?_⟩
  cases a
  · exact ⟨iff_of_false (silent 0 m) (by decide),iff_of_false (safeControl m).safe.1 (by decide),
      iff_of_false (safeControl m).safe.2 (by decide),iff_of_true (safeControl m) (by decide)⟩
  exact ⟨iff_of_true ⟨_,(first 0 m).1⟩ rfl,iff_of_true ⟨_,(sound m).first.1⟩ rfl,
    iff_of_true (sound m).failed rfl,
    iff_of_false (fun h => h.safe.2 (sound m).failed) (by decide)⟩

theorem bridge :
    let x := place 0 m true
    let c := sender m true
    c.row 0 (c.tap 2)=false ∧ c.row 9 (c.tap 2)=true ∧
    (sender m false).row 9 (c.tap 2)=false ∧
    Binary.parse c 5 (c.row 179) 2 Siren.flag=true ∧
    (firstFour m=key ↔ m=false) ∧ c.row 191 (c.tap 4)=true ∧
    nextFour m 191≠key ∧ pins 0 (run x 5774)=key ∧
    Binary.parse c 5 (c.row 2887) 4 ([true,false]++Siren.flag)=true ∧
    Port.Clear x 256400 ∧ Port.sample x 256400=false ∧ Break x 3333225 ∧
    (∀w : Input,(∀t<5774,history 0 m true w t=run x t) ∧
      pins 0 (history 0 m true w 5774)=w ∧
      ((∃t,history 0 m true w (t+13) 0≠history 0 m true w t 0) ↔ w=key)) ∧
    pins 0 (history 0 m false key 5774)=key ∧
    (∀t,face (history 0 m false key t)=beat t) := by
  obtain ⟨a,b,c,d,e,f,_⟩ := generated m
  obtain ⟨_,_,_,_,_,u,_,v⟩ := launches m
  refine ⟨a,b,c,u,?_,e,f,physical m,v,(samples m).1,(samples m).2,sound m,
    fun w => ⟨fun _ l => if_pos l,literal 0 m true w,(decision m w).2⟩,
    literal 0 m false key,spurious m⟩
  rw [d]
  cases m <;> decide +kernel

theorem beyond (k : Nat) :
    let c := suffix m
    let t := Binary.elapsed Refrain.program [true] (1+4*k)
    c.x=run (place 0 m true) 18 ∧ Binary.Loaded c Refrain.program ∧
    (Refrain.current true (1+4*k)).tape=(original true (8+4*k)).tape ∧
    Binary.parse c 4 (c.row t) (1+4*k) (List.replicate (k+1) Siren.flag).flatten=true :=
  ⟨rfl,shared m,(agrees (4*k)),train m k⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
