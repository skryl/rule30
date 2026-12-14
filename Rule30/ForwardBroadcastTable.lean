import Rule30.ForwardBroadcastTableC

namespace Rule30.ForwardBroadcast

/- Kernel checks for arrival classes 24 through 31. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified24 : Verified 24 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified25 : Verified 25 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified26 : Verified 26 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified27 : Verified 27 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified28 : Verified 28 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified29 : Verified 29 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified30 : Verified 30 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified31 : Verified 31 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified (p : Fin 32) : Verified p := by
  match p with
  | ⟨0,_⟩ => exact verified0
  | ⟨1,_⟩ => exact verified1
  | ⟨2,_⟩ => exact verified2
  | ⟨3,_⟩ => exact verified3
  | ⟨4,_⟩ => exact verified4
  | ⟨5,_⟩ => exact verified5
  | ⟨6,_⟩ => exact verified6
  | ⟨7,_⟩ => exact verified7
  | ⟨8,_⟩ => exact verified8
  | ⟨9,_⟩ => exact verified9
  | ⟨10,_⟩ => exact verified10
  | ⟨11,_⟩ => exact verified11
  | ⟨12,_⟩ => exact verified12
  | ⟨13,_⟩ => exact verified13
  | ⟨14,_⟩ => exact verified14
  | ⟨15,_⟩ => exact verified15
  | ⟨16,_⟩ => exact verified16
  | ⟨17,_⟩ => exact verified17
  | ⟨18,_⟩ => exact verified18
  | ⟨19,_⟩ => exact verified19
  | ⟨20,_⟩ => exact verified20
  | ⟨21,_⟩ => exact verified21
  | ⟨22,_⟩ => exact verified22
  | ⟨23,_⟩ => exact verified23
  | ⟨24,_⟩ => exact verified24
  | ⟨25,_⟩ => exact verified25
  | ⟨26,_⟩ => exact verified26
  | ⟨27,_⟩ => exact verified27
  | ⟨28,_⟩ => exact verified28
  | ⟨29,_⟩ => exact verified29
  | ⟨30,_⟩ => exact verified30
  | ⟨31,_⟩ => exact verified31
  | ⟨n+32,_⟩ => omega

theorem writes (p : Fin 32) (m : ForwardBalance.Mode) : Writes p m := by
  have h := (verified p).1 m.index
  rwa [ForwardBalance.Mode.decode] at h

theorem routes (p : Fin 32) (m : ForwardBalance.Mode) : Routes p m := by
  have h := (verified p).2 m.index
  rwa [ForwardBalance.Mode.decode] at h

end Rule30.ForwardBroadcast
