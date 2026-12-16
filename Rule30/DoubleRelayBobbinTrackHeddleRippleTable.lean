import Rule30.DoubleRelayBobbinTrackHeddleRippleStrip

/-! The accepted pair is high then low at site 17. Every other
pair launches the same terminal column, with the same timing. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

/-- The required 17-bit window of a waiting turn. -/
def waiting : Cell := ⟨17,[0x997a]⟩
/-- Once this shorter window appears, further inputs are immaterial. -/
def sent : Cell := ⟨15,[0x597a]⟩

/-- Of the two sites adjacent to the waiting window, only the first
enters the test. In particular, everything to its east is unrestricted. -/
def extend (u : Cell) (b : Bool) : Cell :=
  ⟨18,u.data.map (fun z => z+2^17*b.toNat)⟩

def early : Cell := ⟨17,[0x2199]⟩
def late (a : Bool) : Cell :=
  if a then ⟨17,[0xf4bc]⟩ else ⟨17,[0x54bc,0xd4bc,0x154bc,0x1d4bc]⟩

def release (a b : Bool) := !a || b
def exit (a b : Bool) : Cell := if release a b then sent else waiting

/-- At site 2 the contact turn and the next block are still quiet.
One transition block follows, then the permanent high pattern. Here
time is measured from the start of the block after the contact. -/
def rising (t : Nat) :=
  if t<11 then Hold.out false t else
  if t<22 then (0x88:Nat).testBit (t%11) else Hold.out true t

private def setup : List Cell :=
    [⟨18,[0x1ef0b,0x2ef0b,0x3ef0b]⟩]

private def middle : Bool → List Cell
  | false =>
    [⟨18,[0x72ef,0x272ef]⟩,
     ⟨18,[0x9e21,0x29e21,0x39e21]⟩,
     ⟨18,[0xe373,0x1e373,0x2e373,0x3e373]⟩,
     ⟨18,[0x351d,0x1351d,0x2351d,0x3351d]⟩,
     ⟨18,[0x55a5,0x1d5a5,0x255a5,0x355a5,0x3d5a5]⟩]
  | true =>
    [⟨18,[0x372ef]⟩,
     ⟨18,[0x11e21]⟩,
     ⟨18,[0x1a373,0x3a373]⟩,
     ⟨18,[0xb51d,0x2b51d]⟩,
     ⟨18,[0x195a5,0x295a5,0x395a5]⟩]

private def finish : Bool → Bool → List Cell
  | false,false =>
    [⟨18,[0x5786,0xd786,0x15786,0x25786,0x2d786,0x35786]⟩,
     ⟨18,[0xd0ca,0x150ca,0x250ca,0x2d0ca,0x350ca,0x3d0ca]⟩]
  | false,true =>
    [⟨18,[0x5786,0x15786,0x25786,0x3d786]⟩,
     ⟨18,[0x50ca,0xd0ca,0x150ca,0x2d0ca,0x350ca,0x3d0ca]⟩]
  | true,false =>
    [⟨18,[0x11786,0x31786]⟩,
     ⟨18,[0x1b0ca,0x3b0ca]⟩]
  | true,true =>
    [⟨18,[0x21786]⟩,
     ⟨18,[0x330ca]⟩]

private def rise : List Cell :=
    [⟨14,[0xf0b]⟩,
     ⟨13,[0x1199]⟩,
     ⟨12,[0xaef]⟩,
     ⟨12,[0xa21]⟩,
     ⟨12,[0xb73]⟩,
     ⟨12,[0x91d]⟩,
     ⟨12,[0xfa5]⟩,
     ⟨12,[0xbc]⟩,
     ⟨11,[0x186]⟩,
     ⟨10,[0x2ca]⟩,
     ⟨9,[0x7a]⟩,
     ⟨9,[0x8b,0x18b]⟩,
     ⟨9,[0xd9,0x1d9]⟩,
     ⟨9,[0x4f,0x14f]⟩,
     ⟨9,[0xf1,0x171,0x1f1]⟩,
     ⟨8,[0x1b]⟩,
     ⟨8,[0x29,0xa9]⟩,
     ⟨8,[0x6f,0xaf,0xef]⟩,
     ⟨8,[0x20,0xa0]⟩,
     ⟨8,[0x70,0xb0,0xf0]⟩,
     ⟨7,[0x19]⟩,
     ⟨6,[0x2e]⟩,
     ⟨6,[0x23]⟩,
     ⟨5,[0x15]⟩,
     ⟨5,[0x15]⟩,
     ⟨5,[0x15]⟩,
     ⟨5,[0x15]⟩,
     ⟨5,[0x15]⟩,
     ⟨5,[0x15]⟩,
     ⟨5,[0x14]⟩,
     ⟨5,[0x16]⟩,
     ⟨5,[0x12]⟩]

private theorem checks :
    check (Hold.out false) early 0 ⟨18,[0x997a,0x2997a]⟩ setup=true ∧
    (∀a, check (Hold.out false) (late a) 2 (extend early a) (middle a)=true) ∧
    (∀a b, check (Hold.out false) (exit a b) 8 (extend (late a) b) (finish a b)=true) ∧
    check rising ⟨5,[30]⟩ 0 sent rise=true := by decide +kernel

variable {x : Row}

theorem setupStrip (h : Ready x) (e : Ends x waiting) :
    On (run x 2) 2 ∧ Ends (run x 2) early ∧ ∀i<2,sample x i=Hold.out false i := by
  have w : word x 0 17=0x997a := List.mem_singleton.mp e
  have a : Ends x ⟨18,[0x997a,0x2997a]⟩ := by
    change word x 0 18 ∈ [0x997a,0x2997a]
    rcases Switch.extension x 17 with g|g <;> rw [g,w] <;> decide
  obtain ⟨r,s,p⟩ := strip (start.mp h) a checks.1
  refine ⟨r,s,?_⟩
  intro i l
  simpa only [Nat.zero_add] using p i l

theorem middleStrip (a : Bool) (h : On x 2) (e : Ends x (extend early a)) :
    On (run x 6) 8 ∧ Ends (run x 6) (late a) ∧
    ∀i<6,sample x i=Hold.out false (2+i) := by
  cases a
  · exact strip h e (checks.2.1 false)
  · exact strip h e (checks.2.1 true)

theorem finishStrip (a b : Bool) (h : On x 8) (e : Ends x (extend (late a) b)) :
    Ready (run x 3) ∧ Ends (run x 3) (exit a b) ∧
    ∀i<3,sample x i=Hold.out false (8+i) := by
  rw [start]
  cases a <;> cases b <;> exact strip h e (checks.2.2.1 _ _)

theorem sentStrip (h : Ready x) (e : Ends x sent) :
    Hold.Safe (run x 33) true ∧ ∀i<33,sample x i=rising i := by
  obtain ⟨r,s,p⟩ := strip (start.mp h) e checks.2.2.2
  have w : word (run x 33) 0 5=30 := List.mem_singleton.mp s
  refine ⟨Hold.high (start.mpr r) ?_ ?_ ?_,?_⟩
  · exact (Center.word_bit (run x 33) 0 (by decide : 2<5)).symm.trans (by rw [w];decide)
  · exact (Center.word_bit (run x 33) 0 (by decide : 3<5)).symm.trans (by rw [w];decide)
  · exact (Center.word_bit (run x 33) 0 (by decide : 4<5)).symm.trans (by rw [w];decide)
  intro i l
  simpa only [Nat.zero_add] using p i l

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
