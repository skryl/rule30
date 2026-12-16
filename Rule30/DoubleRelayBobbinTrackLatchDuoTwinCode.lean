import Rule30.DoubleRelayBobbinTrackLatchDuoTwinFrame

/-! A 43-cell header. The low 14 positions contain two fixed ones,
three ordinary data cells and one complemented data cell. The remaining
29 sites are blank. At tick two there is a single optional inhibit pin. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

def header (a b c d : Bool) :=
  0x840 + (!a).toNat*256 + b.toNat*512 + c.toNat*4096 + d.toNat*8192

def Loaded (x : Row) (A : Int) (a b c d : Bool) :=
  Frame x A 122 (header a b c d)

def trial (x : Row) (A : Int) (inhibit : Bool) :=
  if inhibit then Frame.block (run x 2) (A+8) else run x 2

def stored (a b c d inhibit : Bool) :=
  let w := walk 122 (header a b c d) 2
  if inhibit then w ||| 2^10 else w

def early (a b inhibit : Bool) := a && b && !inhibit

def output (a b c d inhibit : Bool) := early a b inhibit || (c && d)

def Check (w : Nat) (first last : Bool) :=
  (walk 198 w 14).testBit 16=first ∧ (walk 198 w 36).testBit 38=last ∧
  (if first then matchBand (walk 198 w 14) 16 5 (flight 7) (198+38*14)
   else if last then matchBand (walk 198 w 36) 38 5 (flight 7) (198+38*36)
   else matchBand (walk 198 w 16) 18 9 (shield 6) (198+38*16))

instance (w : Nat) (first last : Bool) : Decidable (Check w first last) := by
  unfold Check
  infer_instance

variable {x : Row} {A : Int} {a b c d : Bool}

namespace Loaded

theorem pins (g : Loaded x A a b c d) :
    x (A+8)=(!a) ∧ x (A+9)=b ∧ x (A+12)=c ∧ x (A+13)=d := by
  change x (A+↑(8:Nat))=_ ∧ x (A+↑(9:Nat))=_ ∧ x (A+↑(12:Nat))=_ ∧ x (A+↑(13:Nat))=_
  rw [Frame.sensor g 8 (by decide),Frame.sensor g 9 (by decide),
    Frame.sensor g 12 (by decide),Frame.sensor g 13 (by decide)]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem nand (g : Loaded x A a b c d) : run x 2 (A+8)=(!(a && b)) := by
  rw [show A+8=A-↑(2:Nat)+↑(10:Nat) by omega,
    (Frame.advance g 2).sensor 10 (by decide)]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem level (g : Loaded x A a b c d) (i : Bool) :
    Frame (trial x A i) (A-2) 198 (stored a b c d i) := by
  have f := Frame.advance g 2
  cases i
  · exact f
  have q := f.force 10 (by decide)
  rw [show A-↑(2:Nat)+↑(10:Nat)=A+8 by omega] at q
  exact q

theorem unchanged (g : Loaded x A a b c d) (m : (a && b)=false) :
    trial x A true=run x 2 := by
  funext j
  change Frame.block (run x 2) (A+8) j=_
  by_cases e : j=A+8
  · rw [Frame.block,if_pos e,e,g.nand,m];rfl
  exact if_neg e

end Loaded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem tested (a b c d i : Bool) :
    Check (stored a b c d i) (early a b i) (output a b c d i) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
