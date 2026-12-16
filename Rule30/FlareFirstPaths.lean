import Rule30.FlareFirstWave

/-! The 48 sufficient phases. Each certificate gives the time correction,
the point of entry into the wave and a list of shifts and prefix masks.
Reproduce with python flare_first.py --certificates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First

set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

def paths : Nat → Option (Int × Nat × Moves)
  | 0 => some (-5,11,[(true,0x51415041),(true,0x2822082),(true,0x80880888),(false,0x11110111),(false,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | 4 => some (-2,11,[(true,0x56575655)])
  | 9 => some (-1,1,[(false,0xe6c6a4c6),(true,0xefefefef)])
  | 11 => some (-5,11,[(true,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | 12 => some (4,0,[(false,0x55155115),(false,0xe2c6a4c6),(false,0x45554555),(true,0xa282a082),(true,0x40440444),(false,0x44440444),(false,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x40440444),(true,0x40404040),(false,0x54555455)])
  | 13 => some (2,0,[(true,0x44440444),(false,0x44440444),(false,0x44440444),(true,0x80808080),(true,0x40004),(false,0x40400040),(false,0x8080808),(false,0x11100110),(false,0xa080a080),(true,0x40404),(true,0x40404000),(false,0x54555455)])
  | 21 => some (-3,5,[(true,0x88880888),(true,0x666e666e)])
  | 22 => some (-5,11,[(true,0x51415041),(true,0x1411041),(false,0x6862482),(true,0xc0c80888),(false,0x11150115),(true,0xa202a002),(true,0x80800888),(true,0x56575655)])
  | 24 => some (2,0,[(true,0x44440444),(false,0x44440444),(false,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x40440444),(true,0x40404040),(false,0x54555455)])
  | 25 => some (0,0,[(true,0x51415041),(false,0x6862486),(true,0xc0c84888),(false,0x11150115),(false,0xe2c2a0c2),(true,0x40c404c4),(true,0x40484048),(false,0x54555455)])
  | 32 => some (-3,11,[(false,0x55155115),(true,0xa282a082),(true,0x80880888),(true,0x56575655)])
  | 33 => some (-5,11,[(true,0x44440444),(true,0x80808080),(true,0x80008),(true,0x56575655)])
  | 36 => some (0,0,[(false,0xe6c6a4c6),(true,0xc0c484c4),(true,0x40484048),(false,0x54555455)])
  | 38 => some (-4,11,[(true,0xa282a082),(true,0x80880888),(false,0x11110111),(false,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | 41 => some (1,0,[(true,0x44440444),(true,0x80808080),(false,0x1010101),(false,0x11011001),(false,0x2822082),(true,0x40440444),(true,0x80808080),(true,0x40004),(false,0x40400040),(false,0x8080808),(false,0x11100110),(false,0xa080a080),(true,0x40404),(true,0x40404000),(false,0x54555455)])
  | 48 => some (-2,1,[(true,0xefefefef)])
  | 49 => some (-4,11,[(true,0x88880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | 50 => some (-6,5,[(true,0x51415041),(true,0x1411041),(true,0x2822082),(true,0x80880888),(true,0x666e666e)])
  | 51 => some (3,0,[(false,0xe6c6a4c6),(false,0x45554555),(true,0xa282a082),(true,0x40440444),(false,0x44440444),(false,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x40440444),(true,0x40404040),(false,0x54555455)])
  | 55 => some (-5,5,[(true,0x44440444),(true,0x40404040),(true,0x800080),(false,0x1010100),(false,0x22002000),(true,0x80000800),(true,0x80008),(false,0x10100010),(false,0x40404040),(true,0x800080),(false,0x1010100),(false,0x11001000),(true,0x1001000),(true,0x2002000),(true,0x80000800),(true,0x666e666e)])
  | 59 => some (-2,5,[(true,0x666e666e)])
  | 60 => some (-4,11,[(true,0x51415041),(false,0x6862486),(true,0xc0c84888),(false,0x11150115),(true,0xa202a002),(true,0x80800888),(true,0x56575655)])
  | 63 => some (1,0,[(false,0xe6c6a4c6),(true,0xc0c848c8),(false,0x15150515),(false,0xe6c2a4c2),(true,0x40c404c4),(true,0x40484048),(false,0x54555455)])
  | 64 => some (-1,5,[(false,0xe6c6a4c6),(true,0xc0c848c8),(true,0x4840484),(false,0x45410540),(false,0x19081808),(false,0x11902190),(false,0xa191a190),(true,0x11091808),(true,0x9091800),(false,0x13802180),(true,0x81081808),(true,0x666e666e)])
  | 66 => some (-5,5,[(true,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x802080),(false,0x1110110),(false,0x51405000),(true,0x1001040),(true,0x2802000),(true,0x80000808),(true,0x666e666e)])
  | 71 => some (-4,11,[(true,0xa282a082),(true,0x80880888),(true,0x56575655)])
  | 75 => some (-1,0,[(true,0x44440444),(true,0x40404040),(false,0x54555455)])
  | 76 => some (-3,11,[(true,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | 86 => some (-1,1,[])
  | 87 => some (-3,11,[(true,0x88880888),(false,0x11110111),(false,0x51415041),(true,0x1411041),(false,0x6862482),(true,0xc0c80888),(false,0x11150115),(true,0xa202a002),(true,0x80800888),(true,0x56575655)])
  | 88 => some (-5,5,[(true,0x51415041),(true,0x2822082),(true,0x80880888),(true,0x666e666e)])
  | 90 => some (2,0,[(false,0x55155115),(true,0xa282a082),(true,0x40440444),(false,0x44440444),(false,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x40440444),(true,0x40404040),(false,0x54555455)])
  | 91 => some (0,0,[(true,0x44440444),(true,0x80808080),(true,0x40004),(false,0x40400040),(false,0x8080808),(false,0x11100110),(false,0xa080a080),(true,0x40404),(true,0x40404000),(false,0x54555455)])
  | 98 => some (-3,11,[(false,0xe6c6a4c6),(true,0xc0c848c8),(false,0x15150515),(true,0xa282a002),(true,0x80800888),(true,0x56575655)])
  | 102 => some (0,0,[(true,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x40440444),(true,0x40404040),(false,0x54555455)])
  | 103 => some (-2,11,[(true,0x88880888),(true,0x4040404),(false,0x44400440),(false,0x8080808),(false,0x11100110),(false,0xa080a080),(true,0x80808),(true,0x8080800),(false,0x11000100),(false,0x10001040),(true,0x401000),(false,0x840080),(true,0x40080008),(false,0x10100014),(true,0x2000a000),(true,0x808),(true,0x56575655)])
  | 104 => some (-4,5,[(true,0x88880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x802080),(false,0x1110110),(false,0x51405000),(true,0x1001040),(true,0x2802000),(true,0x80000808),(true,0x666e666e)])
  | 105 => some (-6,11,[(true,0x51415041),(true,0x1411041),(true,0x2822082),(true,0x80880888),(false,0x11110111),(false,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | 109 => some (-3,11,[(true,0x88880888),(true,0x56575655)])
  | 116 => some (5,0,[(false,0xe6c6a4c6),(false,0x45554555),(false,0xe6c6a446),(false,0x44554455),(true,0xa082a082),(true,0x440444),(false,0x44440440),(false,0x88080808),(false,0x11100111),(false,0xa082a082),(true,0x440444),(true,0x40404040),(false,0x54555455)])
  | 118 => some (1,0,[(true,0xa282a082),(true,0x40440444),(false,0x44440444),(false,0x44440444),(true,0x80808080),(true,0x40004),(false,0x40400040),(false,0x8080808),(false,0x11100110),(false,0xa080a080),(true,0x40404),(true,0x40404000),(false,0x54555455)])
  | 120 => some (-3,5,[(true,0x44440444),(false,0x44440444),(false,0x44440444),(true,0x40404040),(true,0x800080),(false,0x1010100),(false,0x22002000),(true,0x80000800),(true,0x80008),(false,0x10100010),(false,0x40404040),(true,0x800080),(false,0x1010100),(false,0x11001000),(true,0x1001000),(true,0x2002000),(true,0x80000800),(true,0x666e666e)])
  | 126 => some (-4,5,[(true,0xa282a082),(true,0x80880888),(true,0x666e666e)])
  | 129 => some (1,0,[(true,0xa282a082),(true,0x40440444),(false,0x44440444),(false,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x40440444),(true,0x40404040),(false,0x54555455)])
  | 137 => some (-4,11,[(true,0x88880888),(false,0x11110111),(true,0x22022002),(true,0x80800880),(true,0x56575655)])
  | 138 => some (-6,11,[(true,0x88880888),(true,0x4040404),(true,0x80808000),(true,0x8),(true,0x56575655)])
  | 140 => some (1,0,[(false,0x55155115),(false,0xe2c6a4c6),(true,0xc0c484c4),(true,0x40484048),(false,0x54555455)])
  | 141 => some (-1,11,[(true,0x44440444),(false,0x44440444),(false,0x88880888),(false,0x11110111),(false,0xa282a082),(true,0x80880888),(true,0x8080808),(false,0x11100110),(false,0x50405040),(true,0x401040),(false,0x4840480),(true,0x40480008),(false,0x10140014),(true,0xa000a000),(true,0x808),(true,0x56575655)])
  | _ => none

def safe (p : Nat) : Bool :=
  match paths p with
  | none => true
  | some (z,t,ms) => decide (ms.length≤18 ∧ -6≤z ∧ z≤5) &&
      checks p (starts p) z t ms

theorem count : ((List.range 143).filter (fun p => (paths p).isSome)).length = 48 := by
  decide +kernel

theorem correct : ∀ p : Fin 143, safe p.val=true := by decide +kernel

theorem hit {x : Row} {a : Int} {p : Fin 143} {z : Int} {t : Nat} {ms : Moves}
    (h : Changed x a p.val) (g : Aligned a p.val) (l : 20≤a)
    (j : paths p.val=some (z,t,ms)) :
    Due x (2*a+z) ∧ -6≤z ∧ z≤5 := by
  have m := correct p
  simp only [safe,j,Bool.and_eq_true,decide_eq_true_eq] at m
  exact ⟨checked m.2 h.band g (by omega),m.1.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
