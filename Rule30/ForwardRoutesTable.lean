import Rule30.ForwardRoutesTableC

namespace Rule30.ForwardRoutes
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem check24 : Checked 24 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check25 : Checked 25 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check26 : Checked 26 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check27 : Checked 27 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check28 : Checked 28 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check29 : Checked 29 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check30 : Checked 30 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check31 : Checked 31 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem verified (p : Fin 32) : Valid p := by
  apply unpack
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

end Rule30.ForwardRoutes
