import Rule30.TrackBeaconDeck
import Rule30.TrackBeaconPhase

/-! All three physical preparations of a Script tape have dates
which are affine functions of the corresponding positional value. -/
namespace Rule30.TrackBeacon.Residue.Deck
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Ruler (frame)
set_option Elab.async false

structure Drive where
  row : Word → Row
  origin : Row
  radix : Radix
  base : Nat
  scale : Nat
  extra : Nat
  installed : ∀w,row w=frame origin (extra+scale*radix.apply w base)
  returns : Returns origin

namespace Drive

def beacon : Drive where
  row w := clock.row (age clock 0 Script.payload w)
  origin := clock.x
  radix := marks
  base := 32768*Queue.body Script.payload
  scale := 1
  extra := bias clock 0
  installed w := by
    rw [Queue.Fast.Clock.row,age,show clock.P=1 from rfl,Nat.mul_zero,Nat.pow_zero,
      Nat.one_mul,Nat.one_mul,Nat.one_mul,marks_code]
  returns := Returns.clock clock

def standard : Drive where
  row := Script.encoding.row
  origin := (Queue.panel Script.source).e.seed
  radix := octal
  base := 0
  scale := (Queue.panel Script.source).P
  extra := (Queue.panel Script.source).P+1
  installed w := by
    rw [Script.encoding,Queue.encoded,Queue.prepared,Queue.stamp,Queue.formula,
      Nat.pow_zero,Nat.one_mul,octal_code,Nat.mul_add,Nat.mul_one]
    congr 1
    ac_rfl
  returns := by
    apply Returns.blank (L:=(Queue.data Script.source).length+1)
    intro i hi
    apply HeadSplit.above
    omega

def span : Drive where
  row := (TrackSignal.Span.code Script.payload).row
  origin := (TrackSignal.Span.clock Script.payload).x
  radix := binary
  base := 0
  scale := (TrackSignal.Span.clock Script.payload).P*2
  extra := (TrackSignal.Span.clock Script.payload).P*5
  installed w := by
    rw [TrackSignal.Span.encoded,Queue.Fast.Clock.row,Queue.Binary.age,Nat.pow_zero,Nat.one_mul,
      binary_code,Nat.mul_add,←Nat.mul_assoc,Nat.add_comm]
  returns := Returns.clock _

variable (d : Drive)

def age (u : Word) := d.extra+d.scale*d.radix.apply u d.base

structure Shadow (b : Int) (k m : Nat) (u v : Word) : Prop where
  long : k≤u.length
  size : u.length=v.length
  first : u.take k=v.take k
  movie : trace b (d.row u)=trace b (d.row v)
  align : ∃D,m∣D ∧ frame (d.row u) D=d.row v

theorem hide (b : Int) (k : Nat) {m : Nat} (hm : 0<m) :
    ∃M,0<M ∧ ∀u v,d.radix.Below u v →
      d.radix.apply u d.base%M=d.radix.apply v d.base%M →
      k≤u.length → u.take k=v.take k → d.Shadow b k m u v := by
  obtain ⟨p,pos,r⟩ := d.returns b
  refine ⟨m*p,Nat.mul_pos hm pos,?_⟩
  intro u v g z l h
  have e : d.age u≤d.age v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (g.monotone (Nat.le_refl _))) _
  have f : d.age u%(m*p)=d.age v%(m*p) := add rfl (mul rfl z)
  obtain ⟨n,a⟩ := offset e f
  let D := m*p*n
  have restore : ∀i≥b,frame d.origin D i=d.origin i := by
    rw [show D=p*(m*n) by unfold D;rw [Nat.mul_comm m p,Nat.mul_assoc]]
    exact Returns.multiple r _
  have later : d.age v=d.age u+D := a
  have prep (w : Word) : d.row w=frame d.origin (d.age w) := d.installed w
  refine ⟨l,g.size,h,?_,D,?_,?_⟩
  · have rows : ∀i≥b,d.row v i=d.row u i := by
      intro i hi
      rw [prep,prep,later,Nat.add_comm _ D,Ruler.add]
      exact Ruler.same restore _ i hi
    funext t j
    exact (Ruler.same rows t _ (by omega)).symm
  · exact ⟨p*n,Nat.mul_assoc ..⟩
  rw [prep,prep,later,Ruler.add]

end Drive
end Rule30.TrackBeacon.Residue.Deck
