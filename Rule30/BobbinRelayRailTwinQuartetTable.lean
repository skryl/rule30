import Rule30.BobbinRelayRailTwinQuartetRun

/-! All 256 label maps are available without changing the upper
count. Each table entry uses at most nine operations. The physical
certificate for a word is independent of the incoming label. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 16000

namespace Table

private instance allLabels (p : Label → Prop) [DecidablePred p] : Decidable (∀j,p j) :=
  decidable_of_iff (p .a ∧ p .b ∧ p .c ∧ p .d) (by
    constructor
    · rintro ⟨a,b,c,d⟩ j
      cases j <;> assumption
    · exact fun h => ⟨h .a,h .b,h .c,h .d⟩)

def index : Label → Nat
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

/-- The two low-order bits choose swap, turn, merge, or end. -/
def read : Nat → Nat → List Op
  | 0,_ => []
  | n+1,w =>
    match w%4 with
    | 0 => .swap :: read n (w/4)
    | 1 => .turn :: read n (w/4)
    | 2 => .merge :: read n (w/4)
    | _ => []

/-- For each pair of first images, pack 16 programs into 20 bits each.
The table was found by breadth-first search over the three generators. -/
def row : Label → Label → Nat
  | .a, .a => 0xca40312400d64032920c4840e62403484034920358400d24003a400e920ca990d29903a9903a4a
  | .a, .b => 0x346540000335495000d600d140e65400e440034835485000e503a650003a00d6100349000e900ea6
  | .a, .c => 0xc910d59500d51003120d585e65650398500e62003450399500391000d2031210398900d21034a6
  | .a, .d => 0xca65003250d185000ca03244356540354400c480d1950000cd5254003580032900c4900359032a6
  | .b, .a => 0xd19100c51035480d64400035039910000e0349503549000e1003a6003a900d6503485000ea0ea65
  | .b, .b => 0x362400c640c6123548403184038a400e12000e4319590395900e4a00e990d524003840039200ea4
  | .b, .c => 0x365435244000c6003440352538a650038a00e6500c6100e2900e5600039000d40e644000380d254
  | .b, .d => 0x3656500d85003620346500d950d49100318000d100d89003190c6560d521346440314400d5203591
  | .c, .a => 0x325400d58000343124400d590e6560039900d29000c40039800e540d244031250034a00d2534a65
  | .c, .b => 0xd91003520c64400d4503521038a60038900e6100c65000e20e5650038500031000e60039503491
  | .c, .c => 0xda403692035240d5840da990e24a0e299399590d4840389200e2403984035640e61200e64034a4
  | .c, .d => 0xda65000da0036500c8500369036a600d49035610364400d48031910351400c95003560000d0c491
  | .d, .a => 0xca60032100d1900ca9000320d591000c50c49500d180035135491035950032a0c4850358532a65
  | .d, .b => 0x3656000d90318903461000d835254031950035400c6203185c65650d5250034600d44d52440d654
  | .d, .c => 0xda600da900361000c90036a36a650d48503565000360d4950c654000d5000c8356440031431254
  | .d, .d => 0x324a036990d9590329900d92036a400d840032403612003640c6240d18400c9200c8403464032a4

def program (imageA imageB imageC imageD : Label) :=
  read 9 ((row imageA imageB >>> (20*(index imageC+4*index imageD))) % 2^20)

def covers (imageA imageB imageC imageD : Label) :=
  let u := program imageA imageB imageC imageD
  u.length≤9 ∧ span u≤2142 ∧ ticks u≤1602 ∧
  (label u .a,raise u .a)=(imageA,0) ∧ (label u .b,raise u .b)=(imageB,0) ∧
  (label u .c,raise u .c)=(imageC,0) ∧ (label u .d,raise u .d)=(imageD,0)

theorem all : ∀imageA imageB imageC imageD, covers imageA imageB imageC imageD := by
  unfold covers
  decide +kernel

def compile (f : Label → Label) := program (f .a) (f .b) (f .c) (f .d)

theorem bound (f : Label → Label) :
    (compile f).length≤9 ∧ span (compile f)≤2142 ∧ ticks (compile f)≤1602 := by
  have h := all (f .a) (f .b) (f .c) (f .d)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem correct (f : Label → Label) (j : Label) :
    (label (compile f) j,raise (compile f) j)=(f j,0) := by
  obtain ⟨_,_,_,a,b,c,d⟩ := all (f .a) (f .b) (f .c) (f .d)
  cases j
  · exact a
  · exact b
  · exact c
  · exact d

theorem physical {x s : Tape} {n i : Nat} {j : Label}
    (f : Label → Label) (h : AtLabel x n i j) (d : drop x n=load (compile f) s) :
    AtLabel (steps x (ticks (compile f))) (n+span (compile f)) i (f j) ∧
    drop (steps x (ticks (compile f))) (n+span (compile f))=s := by
  have g := execute _ h d
  have r := Prod.mk.inj (correct f j)
  rwa [r.1,r.2,Nat.add_zero] at g

end Table
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
