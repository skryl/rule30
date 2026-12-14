import Rule30.Crossing.EchoTrain

/-!
The capture and these nine protected steps make a 150-tick operation.
They carry both data bits through to a new fourteen-cell code.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

def bridge : Instr → Op
  | .stay => ⟨14,22,0x7b4,0⟩
  | .lower => ⟨14,22,0x7b4,0⟩
  | .swap => ⟨14,22,0x4910,0⟩
  | .upper => ⟨14,22,0x6235,0⟩
  | .merge => ⟨14,22,0x248,0⟩

def recover : Instr → Op
  | .stay => ⟨15,26,0x1a58221,0⟩
  | .lower => ⟨15,26,0x1a58221,0⟩
  | .swap => ⟨15,26,0x77a7a2,0⟩
  | .upper => ⟨15,26,0x1911851,0⟩
  | .merge => ⟨15,26,0x9a7a2,0⟩

def program (g : Instr) : List Op := [bridge g,recover g,terminal,terminal,
  ⟨11,18,0x9370,0⟩,terminal,terminal,⟨18,30,0x3fbf53a9,0⟩,terminal]
private def t0 := [false,false,true,true,false,true,true]
private def t1 := [false,false,true,true,true]
private def t2 := [false,false,true,true,true,false,true]
private def t3 := [false,false,true,true,true,true]
private def t4 := [false,false,true,true,true,true,false]
private def t5 := [false,false,true,true,true,true,true,false]
private def t6 := [false,true,false,true,true,false,true]
private def t7 := [false,true,false,true,true,true]
private def t8 := [false,true,false,true,true,true,false]
private def t9 := [false,true,true,false,false,true,true]
private def t10 := [false,true,true,false,false,true,true,true]
private def t11 := [false,true,true,false,true]
private def t12 := [false,true,true,false,true,true]
private def t13 := [false,true,true,true,false]
private def t14 := [false,true,true,true,true,false]
private def t15 := [true,false,false,true,true]
private def t16 := [true,false,false,true,true,false,true]
private def t17 := [true,false,false,true,true,true]
private def t18 := [true,false,true,false,true,true]
private def t19 := [true,false,true,true,false]
private def t20 := [true,true,false,false,true,true]
private def t21 := [true,true,true,false,true,false]
private def t22 := [true,true,true,true,false,false]
private def t23 := [true,true,true,true,true]
private def t24 := [true,true,true,true,true,true]

private def guards : Instr → List (List Bool)
  | .stay => [t14,t4,t8,t8,t13,t8,t8,t5,t8]
  | .lower => [t14,t4,t8,t8,t13,t8,t8,t5,t8]
  | .swap => [t22,t8,t8,t8,t13,t8,t8,t5,t8]
  | .upper => [t14,t4,t8,t8,t13,t8,t8,t5,t8]
  | .merge => [t14,t4,t8,t8,t13,t8,t8,t5,t8]

private def trace : Instr → Pair → List Train.Trace
  | .stay,(false,false) =>
    [⟨6,0x2f,t20⟩,⟨13,0xe6f,t23⟩,⟨14,0x86f,t0⟩,⟨14,0x86f,t9⟩,⟨17,0x1616f,t11⟩,
     ⟨19,0xe86f,t23⟩,⟨14,0x86f,t23⟩,⟨20,0x75e6f,t10⟩,⟨14,0x86f,t23⟩]
  | .stay,(false,true) =>
    [⟨6,0xf,t18⟩,⟨14,0xa6f,t23⟩,⟨17,0xb86f,t23⟩,⟨14,0x386f,t4⟩,⟨17,0x316f,t19⟩,
     ⟨14,0x386f,t23⟩,⟨14,0x386f,t23⟩,⟨19,0x4666f,t24⟩,⟨14,0x386f,t23⟩]
  | .stay,(true,false) =>
    [⟨6,0x32,t20⟩,⟨11,0x5be,t23⟩,⟨16,0x32fe,t16⟩,⟨14,0x1dbe,t23⟩,⟨16,0xe2fe,t15⟩,
     ⟨21,0x1ddbe,t23⟩,⟨14,0x32fe,t2⟩,⟨16,0x6efe,t24⟩,⟨14,0x1dbe,t23⟩]
  | .stay,(true,true) =>
    [⟨6,0x36,t3⟩,⟨12,0x63e,t23⟩,⟨14,0x1dbe,t23⟩,⟨14,0x32fe,t23⟩,⟨16,0xc5be,t1⟩,
     ⟨17,0x32fe,t6⟩,⟨14,0x1dbe,t23⟩,⟨19,0x2c5be,t24⟩,⟨14,0x32fe,t4⟩]
  | .lower,(false,false) =>
    [⟨6,0xf,t18⟩,⟨14,0xa6f,t23⟩,⟨17,0xb86f,t23⟩,⟨14,0x386f,t4⟩,⟨17,0x316f,t19⟩,
     ⟨14,0x386f,t23⟩,⟨14,0x386f,t23⟩,⟨19,0x4666f,t24⟩,⟨14,0x386f,t23⟩]
  | .lower,(false,true) =>
    [⟨6,0x2f,t20⟩,⟨13,0xe6f,t23⟩,⟨14,0x86f,t0⟩,⟨14,0x86f,t9⟩,⟨17,0x1616f,t11⟩,
     ⟨19,0xe86f,t23⟩,⟨14,0x86f,t23⟩,⟨20,0x75e6f,t10⟩,⟨14,0x86f,t23⟩]
  | .lower,(true,false) =>
    [⟨6,0x32,t20⟩,⟨11,0x5be,t23⟩,⟨16,0x32fe,t16⟩,⟨14,0x1dbe,t23⟩,⟨16,0xe2fe,t15⟩,
     ⟨21,0x1ddbe,t23⟩,⟨14,0x32fe,t2⟩,⟨16,0x6efe,t24⟩,⟨14,0x1dbe,t23⟩]
  | .lower,(true,true) =>
    [⟨6,0x36,t3⟩,⟨12,0x63e,t23⟩,⟨14,0x1dbe,t23⟩,⟨14,0x32fe,t23⟩,⟨16,0xc5be,t1⟩,
     ⟨17,0x32fe,t6⟩,⟨14,0x1dbe,t23⟩,⟨19,0x2c5be,t24⟩,⟨14,0x32fe,t4⟩]
  | .swap,(false,false) =>
    [⟨6,0xd,t3⟩,⟨12,0xd6f,t6⟩,⟨19,0xe86f,t23⟩,⟨14,0x86f,t23⟩,⟨17,0x1616f,t11⟩,
     ⟨19,0xe86f,t23⟩,⟨14,0x86f,t23⟩,⟨20,0x75e6f,t10⟩,⟨14,0x86f,t23⟩]
  | .swap,(false,true) =>
    [⟨6,0x3a,t3⟩,⟨11,0x5be,t23⟩,⟨16,0x32fe,t16⟩,⟨14,0x1dbe,t23⟩,⟨16,0xe2fe,t15⟩,
     ⟨21,0x1ddbe,t23⟩,⟨14,0x32fe,t2⟩,⟨16,0x6efe,t24⟩,⟨14,0x1dbe,t23⟩]
  | .swap,(true,false) =>
    [⟨6,0x17,t20⟩,⟨13,0x146f,t23⟩,⟨16,0x786f,t23⟩,⟨14,0x386f,t23⟩,⟨17,0x316f,t19⟩,
     ⟨14,0x386f,t23⟩,⟨14,0x386f,t23⟩,⟨19,0x4666f,t24⟩,⟨14,0x386f,t23⟩]
  | .swap,(true,true) =>
    [⟨6,0x12,t21⟩,⟨9,0x3e,t23⟩,⟨13,0x1dbe,t23⟩,⟨14,0x32fe,t6⟩,⟨16,0xc5be,t1⟩,
     ⟨17,0x32fe,t6⟩,⟨14,0x1dbe,t23⟩,⟨19,0x2c5be,t24⟩,⟨14,0x32fe,t4⟩]
  | .upper,(false,false) =>
    [⟨6,0x2a,t3⟩,⟨14,0x86f,t23⟩,⟨17,0x1886f,t9⟩,⟨14,0x86f,t23⟩,⟨17,0x1616f,t11⟩,
     ⟨19,0xe86f,t23⟩,⟨14,0x86f,t23⟩,⟨20,0x75e6f,t10⟩,⟨14,0x86f,t23⟩]
  | .upper,(false,true) =>
    [⟨6,0x36,t7⟩,⟨13,0x146f,t23⟩,⟨16,0x786f,t23⟩,⟨14,0x386f,t23⟩,⟨17,0x316f,t19⟩,
     ⟨14,0x386f,t23⟩,⟨14,0x386f,t23⟩,⟨19,0x4666f,t24⟩,⟨14,0x386f,t23⟩]
  | .upper,(true,false) =>
    [⟨6,0x7,t17⟩,⟨9,0x3e,t23⟩,⟨13,0x1dbe,t23⟩,⟨14,0x32fe,t6⟩,⟨16,0xc5be,t1⟩,
     ⟨17,0x32fe,t6⟩,⟨14,0x1dbe,t23⟩,⟨19,0x2c5be,t24⟩,⟨14,0x32fe,t4⟩]
  | .upper,(true,true) =>
    [⟨6,0x17,t22⟩,⟨13,0x5be,t23⟩,⟨16,0x32fe,t2⟩,⟨14,0x1dbe,t23⟩,⟨16,0xe2fe,t15⟩,
     ⟨21,0x1ddbe,t23⟩,⟨14,0x32fe,t2⟩,⟨16,0x6efe,t24⟩,⟨14,0x1dbe,t23⟩]
  | .merge,(false,false) =>
    [⟨6,0x2a,t20⟩,⟨13,0x66f,t23⟩,⟨17,0xb86f,t23⟩,⟨14,0x386f,t4⟩,⟨17,0x316f,t19⟩,
     ⟨14,0x386f,t23⟩,⟨14,0x386f,t23⟩,⟨19,0x4666f,t24⟩,⟨14,0x386f,t23⟩]
  | .merge,(false,true) =>
    [⟨6,0x2a,t18⟩,⟨13,0x66f,t23⟩,⟨17,0xb86f,t23⟩,⟨14,0x386f,t4⟩,⟨17,0x316f,t19⟩,
     ⟨14,0x386f,t23⟩,⟨14,0x386f,t23⟩,⟨19,0x4666f,t24⟩,⟨14,0x386f,t23⟩]
  | .merge,(true,false) =>
    [⟨6,0x2d,t20⟩,⟨11,0x5be,t23⟩,⟨16,0x32fe,t16⟩,⟨14,0x1dbe,t23⟩,⟨16,0xe2fe,t15⟩,
     ⟨21,0x1ddbe,t23⟩,⟨14,0x32fe,t2⟩,⟨16,0x6efe,t24⟩,⟨14,0x1dbe,t23⟩]
  | .merge,(true,true) =>
    [⟨6,0x39,t12⟩,⟨9,0x3e,t23⟩,⟨13,0x1dbe,t23⟩,⟨14,0x32fe,t6⟩,⟨16,0xc5be,t1⟩,
     ⟨17,0x32fe,t6⟩,⟨14,0x1dbe,t23⟩,⟨19,0x2c5be,t24⟩,⟨14,0x32fe,t4⟩]

theorem verified (g : Instr) : Train.safe (program g) :=
  Train.certify (bs:=guards g) (by cases g <;> rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checks (g : Instr) (s : Pair) :
    Train.valid 14 (code (act g s).1 (act g s).2) 6 (word g s)
      (program g) (trace g s) = true := by
  obtain ⟨c,b⟩ := s
  cases g <;> cases c <;> cases b <;> decide +kernel

variable {x : Row} {g : Instr} {s : Pair}

theorem completed (h : Train.present x (program g)) (a : Has x 0 6 (word g s)) :
    State (Train.run x (program g)) (act g s) :=
  Train.sound h a (checks g s)

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
