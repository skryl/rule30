import Rule30.ForwardSwitchTableC

namespace Rule30.ForwardSwitch

/- Independent kernel checks for phase classes 24 through 31. -/
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem check24 : Valid 24 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check25 : Valid 25 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check26 : Valid 26 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check27 : Valid 27 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check28 : Valid 28 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check29 : Valid 29 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check30 : Valid 30 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check31 : Valid 31 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem checked (p : Fin 32) : Valid p := by
  match p with
  | ⟨0,_⟩ => exact check0
  | ⟨1,_⟩ => exact check1
  | ⟨2,_⟩ => exact check2
  | ⟨3,_⟩ => exact check3
  | ⟨4,_⟩ => exact check4
  | ⟨5,_⟩ => exact check5
  | ⟨6,_⟩ => exact check6
  | ⟨7,_⟩ => exact check7
  | ⟨8,_⟩ => exact check8
  | ⟨9,_⟩ => exact check9
  | ⟨10,_⟩ => exact check10
  | ⟨11,_⟩ => exact check11
  | ⟨12,_⟩ => exact check12
  | ⟨13,_⟩ => exact check13
  | ⟨14,_⟩ => exact check14
  | ⟨15,_⟩ => exact check15
  | ⟨16,_⟩ => exact check16
  | ⟨17,_⟩ => exact check17
  | ⟨18,_⟩ => exact check18
  | ⟨19,_⟩ => exact check19
  | ⟨20,_⟩ => exact check20
  | ⟨21,_⟩ => exact check21
  | ⟨22,_⟩ => exact check22
  | ⟨23,_⟩ => exact check23
  | ⟨24,_⟩ => exact check24
  | ⟨25,_⟩ => exact check25
  | ⟨26,_⟩ => exact check26
  | ⟨27,_⟩ => exact check27
  | ⟨28,_⟩ => exact check28
  | ⟨29,_⟩ => exact check29
  | ⟨30,_⟩ => exact check30
  | ⟨31,_⟩ => exact check31
  | ⟨n+32,_⟩ => omega

theorem early (p : Fin 32) (a : Bool) : Local p a := (checked p).1 a

theorem late (p : Fin 32) (m : ForwardBalance.Mode) : Ending p m := by
  have h := (checked p).2 m.index
  rwa [ForwardBalance.Mode.decode] at h

end Rule30.ForwardSwitch
