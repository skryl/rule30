import Rule30.CompassBellApertureSevenSoundPortCheck

/-! A five-cell test on every phase-four row. The masks describe
the possible six- or eight-cell prefixes at intervening ticks. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def Front (x : Row) := x 1=true ∧ x 2=true ∧ x 3=false
def Seed (x : Row) := x 1=false ∧ x 2=false ∧ x 3=true

def permit (a b c d e : Bool) : Bool :=
  a && (b || c || (!(d || e)))

def passes (x : Row) := permit (x 4) (x 5) (x 6) (x 7) (x 8)

variable {x : Row}

private def synchronizePath : List Nat :=
  [0xd9c958c9994858c9,
   0x1596259713852597,
   0xe757e5d66691e5c6,
   0x59c8188899481888,
   0x1194219111852195,
   0xd10150c1914050c1,
   0x586258702842587,
   0x6557655664116546,
   0xa6d4245466942454,
   0xc4d1c4544495c455,
   0xc9c8488989484889,
   0x9100900081009,
   0x1092009212800012]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem synchronizeCheck : compile true 6 0 0xffffffffffffffff synchronizePath=true :=
  by decide +kernel

theorem synchronize (h : Lower x 0 0) (k : Quiet x 14) :
    Canal.trace x 0 0 13 ∧ Seed (run x 13) := by
  have pre : Member x 6 0xffffffffffffffff := by
    have u : ∀z : Fin 64,(0xffffffffffffffff:Nat).testBit z.val=true := by decide +kernel
    exact u ⟨_,bound x 6⟩
  obtain ⟨r,o⟩ := transfer (by decide) (verified synchronizeCheck) h pre (fun _ i l => k i (Nat.lt_succ_of_lt l))
  change (0x1092009212800012:Nat).testBit (prefixAt (run x 13) 6)=true at o
  have u : ∀z : Fin 64,(0x1092009212800012:Nat).testBit z.val=true →
      z.val.testBit 0=false →
      z.val.testBit 0=false ∧ z.val.testBit 1=false ∧ z.val.testBit 2=true :=
    by decide +kernel
  have v := u ⟨_,bound (run x 13) 6⟩ o
  have c : run x 13 1=false := Bool.eq_false_iff.mpr (fun e =>
    k 13 (by decide) ((Canal.atZero _).mpr ⟨r.2.current,e⟩))
  specialize v ((read (run x 13) (i:=0) (w:=6) (by decide)).trans c)
  refine ⟨r,?_⟩
  simp only [read (run x 13) (w:=6) (i:=0) (by decide),read (run x 13) (w:=6) (i:=1) (by decide),
    read (run x 13) (w:=6) (i:=2) (by decide)] at v
  exact v

private def enterPath : List Nat :=
  [0x4040404000404040,
   0x404040400040404,
   0x4440044044000440,
   0x800080808080808]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem enterCheck : compile false 6 0 0x1010101010101010 enterPath=true :=
  by decide +kernel

theorem enter (h : Lower x 0 0) (k : Seed x) :
    Canal.trace x 0 0 4 ∧ Front (run x 4) := by
  have pre : Member x 6 0x1010101010101010 := by
    have u : ∀z : Fin 64,z.val.testBit 0=false →
        z.val.testBit 1=false →
        z.val.testBit 2=true →
        (0x1010101010101010:Nat).testBit z.val=true := by decide +kernel
    apply u ⟨_,bound x 6⟩
    · exact (read x (w:=6) (i:=0) (by decide)).trans k.1
    · exact (read x (w:=6) (i:=1) (by decide)).trans k.2.1
    · exact (read x (w:=6) (i:=2) (by decide)).trans k.2.2
  obtain ⟨r,o⟩ := transfer (by decide) (verified enterCheck) h pre (by simp)
  change (0x800080808080808:Nat).testBit (prefixAt (run x 4) 6)=true at o
  have u : ∀z : Fin 64,(0x800080808080808:Nat).testBit z.val=true →
      z.val.testBit 0=true ∧ z.val.testBit 1=true ∧ z.val.testBit 2=false :=
    by decide +kernel
  have v := u ⟨_,bound (run x 4) 6⟩ o
  refine ⟨r,?_⟩
  simp only [read (run x 4) (w:=6) (i:=0) (by decide),read (run x 4) (w:=6) (i:=1) (by decide),
    read (run x 4) (w:=6) (i:=2) (by decide)] at v
  exact v

private def renewPath : List Nat :=
  [0x10000000100000001000100010000000100000001000000010001000100,
   0x1000100010000000000010001000000010001000000000000000100010000000,
   0x8000000000000000800000008000000080000000800000008000000080,
   0x100010000000100010000000000010001000100000000000100000000000100,
   0x20002000000020002000200020000000000020000000200020002000,
   0x10001000100000000000100010001000100010000000100000001000100010,
   0x4040400000004000404000000040400040004000004000004040000000404000,
   0x8000000080008000800080008000800080000000800080008000800080008,
   0x1010001010000010101000001000001000100010100000001000000010000010,
   0x4000004040400000400040404000004000000000404000004000404040,
   0x404040000040404040400040004040404040400000000040404000400040400,
   0x4040004044000440404004004400040004400040400004004000040044000400,
   0x800080808000008080008080808080808000800000008080800080808080808]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem renewCheck : compile false 8 4 0x800080008000000080008000800000008000800080000000800080008000800 renewPath=true :=
  by decide +kernel

theorem renew (h : Lower x 0 4) (k : Front x) (a : passes x=true) :
    Canal.trace x 0 4 13 ∧ Front (run x 13) := by
  have pre : Member x 8 0x800080008000000080008000800000008000800080000000800080008000800 := by
    have u : ∀z : Fin 256,z.val.testBit 0=true →
        z.val.testBit 1=true →
        z.val.testBit 2=false →
        permit (z.val.testBit 3) (z.val.testBit 4) (z.val.testBit 5) (z.val.testBit 6) (z.val.testBit 7)=true →
        (0x800080008000000080008000800000008000800080000000800080008000800:Nat).testBit z.val=true := by decide +kernel
    apply u ⟨_,bound x 8⟩
    · exact (read x (w:=8) (i:=0) (by decide)).trans k.1
    · exact (read x (w:=8) (i:=1) (by decide)).trans k.2.1
    · exact (read x (w:=8) (i:=2) (by decide)).trans k.2.2
    simp only [read x (w:=8) (i:=3) (by decide),read x (w:=8) (i:=4) (by decide),
      read x (w:=8) (i:=5) (by decide),read x (w:=8) (i:=6) (by decide),
      read x (w:=8) (i:=7) (by decide)]
    exact a
  obtain ⟨r,o⟩ := transfer (by decide) (verified renewCheck) h pre (by simp)
  change (0x800080808000008080008080808080808000800000008080800080808080808:Nat).testBit (prefixAt (run x 13) 8)=true at o
  have u : ∀z : Fin 256,(0x800080808000008080008080808080808000800000008080800080808080808:Nat).testBit z.val=true →
      z.val.testBit 0=true ∧ z.val.testBit 1=true ∧ z.val.testBit 2=false :=
    by decide +kernel
  have v := u ⟨_,bound (run x 13) 8⟩ o
  refine ⟨r,?_⟩
  simp only [read (run x 13) (w:=8) (i:=0) (by decide),read (run x 13) (w:=8) (i:=1) (by decide),
    read (run x 13) (w:=8) (i:=2) (by decide)] at v
  exact v

private def tripPath : List Nat :=
  [0x1110001011000010101000001000001001100010100000001010000010000010,
   0x4000404040400000400040504000004000004010404000004000405040,
   0x484040000840404040400040084040404840400000400040404000400840400,
   0x4041004044000440404104004401040004400040400104004001040044010400,
   0x600040406000004060004040604040404000400020004040600040406040404,
   0x4440444004004440404044000400444004400440000044004040440004004440,
   0x808080808080808080008080808080808080808000808080800080808080808]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem tripCheck : compile false 8 4 0x8000800080808000800080008080800080008000808080008000800080008 tripPath=true :=
  by decide +kernel

theorem trip (h : Lower x 0 4) (k : Front x) (a : passes x=false) :
    Canal.trace x 0 4 7 ∧ Canal.hit (run x 7) 0 := by
  have pre : Member x 8 0x8000800080808000800080008080800080008000808080008000800080008 := by
    have u : ∀z : Fin 256,z.val.testBit 0=true →
        z.val.testBit 1=true →
        z.val.testBit 2=false →
        permit (z.val.testBit 3) (z.val.testBit 4) (z.val.testBit 5) (z.val.testBit 6) (z.val.testBit 7)=false →
        (0x8000800080808000800080008080800080008000808080008000800080008:Nat).testBit z.val=true := by decide +kernel
    apply u ⟨_,bound x 8⟩
    · exact (read x (w:=8) (i:=0) (by decide)).trans k.1
    · exact (read x (w:=8) (i:=1) (by decide)).trans k.2.1
    · exact (read x (w:=8) (i:=2) (by decide)).trans k.2.2
    simp only [read x (w:=8) (i:=3) (by decide),read x (w:=8) (i:=4) (by decide),
      read x (w:=8) (i:=5) (by decide),read x (w:=8) (i:=6) (by decide),
      read x (w:=8) (i:=7) (by decide)]
    exact a
  obtain ⟨r,o⟩ := transfer (by decide) (verified tripCheck) h pre (by simp)
  change (0x808080808080808080008080808080808080808000808080800080808080808:Nat).testBit (prefixAt (run x 7) 8)=true at o
  have u : ∀z : Fin 256,(0x808080808080808080008080808080808080808000808080800080808080808:Nat).testBit z.val=true →
      z.val.testBit 0=true := by decide +kernel
  refine ⟨r,r.2.current,?_⟩
  exact (read (run x 7) (w:=8) (i:=0) (by decide)).symm.trans (u ⟨_,bound _ 8⟩ o)

end Rule30.Watched.Control.Seven.Edge.Sound.Port
