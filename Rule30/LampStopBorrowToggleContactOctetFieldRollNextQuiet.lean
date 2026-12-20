import Rule30.LampStopBorrowToggleContactOctetFieldRollNextSensor

/-!
Absence before the arithmetic output for both parts of a
fixed stationary detector, including the later program marker.
The western continuation and both input bits are still arbitrary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 27000000
set_option maxRecDepth 20000

def gate (v : Row) := fires v ∧ v 44=false ∧ Has v 61 7 0x68 ∧ Has v 81 16 0x3ba7
def watch (v : Row) := Probe.detector.fires (shift v 80)
def alarm (v : Row) := gate v ∨ watch v
def passage (w : Row) (c : Bool) (k : Nat) (x y : Bool) :=
  shift (board w false true x y) (anchor c k)

theorem watching (v : Row) : watch v ↔ ∀i : Fin 28, v (44+↑i.val)=Probe.marker.testBit i.val := by
  rw [watch,Probe.fires]
  apply forall_congr'
  intro i
  rw [shift,show -36+↑i.val+80=44+↑i.val by omega]

theorem slice {v : Row} {p : Int} {a n x y s : Nat} (h : Has v p n x)
    (r : Has v (p+↑s) a y) (l : s+a≤n) (w : y<2^a) :
    (x >>> s)%2^a=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases u : i<a
  · rw [decide_eq_true u,Bool.true_and,h _ (by omega),r _ u]
    congr 1
    omega
  rw [decide_eq_false u,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w
    (Nat.pow_le_pow_right (by decide) (by omega : a≤i)))).symm

private def sign (v : Row) (r : Int) := Has v (41+r) 28 Probe.marker

variable {v : Row} {n t : Nat}

private def patch := 0x279ef279ef279ef279ef279ef279ef279ef279ef279ef279ef279ef279ef279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd
private def base := 0x279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd
private theorem same : ∀i : Fin 212,patch.testBit i.val=base.testBit i.val := by
  decide +kernel
private theorem tails : ∀i : Fin 444,212≤i.val →
    patch.testBit i.val=patch.testBit (i.val-20) := by
  decide +kernel
private theorem absent : ∀s : Fin 193,
    ((Packet.evolve patch s.val >>> (224-s.val))%2^28)≠Probe.marker := by
  decide +kernel

private theorem grow (h : Has v 9 212 base) (e : periodic v) : Has v 9 444 patch := by
  intro i l
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i<212
    · exact (same ⟨i,a⟩).trans (h i a)
    have g : patch.testBit i=patch.testBit (i-20) := tails ⟨i,l⟩ (by simp only;omega)
    rw [g,ih (i-20) (by omega) (by omega),
      show 9+↑i=(9+↑(i-20:Nat)+20:Int) by omega,e _ (by omega)]


private theorem near (h : Has v 9 212 base) (e : periodic v) (l : t≤192) :
    ¬sign (frame v t) (↑(192-t:Nat)) := by
  intro p
  apply absent ⟨t,by omega⟩
  have g := Dial.advance (b:=224-t+28) (grow h e) t (by omega)
  apply slice g _ (Nat.le_refl _) (by decide)
  rw [show (9:Int)+↑(224-t:Nat)=41+↑(192-t:Nat) by omega]
  exact p

private theorem far (e : periodic v) (r : Int) (l : 192≤r) : ¬sign v r := by
  intro h
  have c := h 0 (by decide)
  have b := h 20 (by decide)
  rw [show 41+r+↑(20:Nat)=41+r+↑(0:Nat)+20 by omega,e _ (by omega),←c] at b
  contradiction

private theorem prep (h : Ready v) (k : Nat) :
    Has (frame v (12288*k+12096)) 9 212 base := by
  have g : ∀i,9≤i → frame v (12288*k) i=source false i := by
    intro i a
    rw [h.returned k _ a,h _ a,source,if_neg (by omega)]
  rw [Ruler.add]
  intro i l
  rw [Ruler.same g _ _ (by omega)]
  exact Field.approach i l

private theorem unseen (w : Row) (b x y : Bool) (u : 0<n) (l : t≤time n) :
    ¬sign (frame (board w b true x y) t) (↑(time n)-↑t) := by
  have p : periodic (board w b true x y) := (raw w b true x y).2.2.2.2.2.2
  by_cases g : t+192≤time n
  · exact far (stable p t) _ (by omega)
  let r := 1+(12288*(16*n-1)+12096)
  have a : time n=r+192 := by unfold r time cycle;omega
  have e : Has (frame (board w b true x y) r) 9 212 base := by
    unfold r
    rw [Ruler.add]
    exact prep (launchGate w b true x y).ready (16*n-1)
  let s := t-r
  rw [show (↑(time n)-↑t:Int)=↑(192-s:Nat) by unfold s;omega,
    show t=r+s by unfold s;omega,Ruler.add]
  exact near e (stable p r) (by unfold s;omega)


theorem dark (w : Row) (c x y : Bool) (k : Nat) (l : t≤date c k) :
    ¬watch (Rule30.run (passage w c k x y) t) := by
  rw [watching,passage,transport]
  intro h
  apply unseen w false x y (n:=count c k) (by unfold count;omega) l
  intro i a
  have g := h ⟨i,a⟩
  rw [shift,anchor,date] at g
  simp only at g
  rw [←g,show (44:Int)+↑i+(↑(time (count c k))-3-↑t)=41+(↑(time (count c k))-↑t)+↑i by omega]

theorem quiet (w : Row) (c x y : Bool) (k : Nat) (l : t<date c k) :
    ¬alarm (Rule30.run (passage w c k x y) t) := by
  rintro (h|h)
  · have g := h.1
    rw [passage,transport,shifted,show anchor c k-↑t+3=↑(date c k)-↑t by unfold anchor;omega] at g
    exact early w false x y (n:=count c k) (by unfold count;omega) l g.2
  exact dark w c x y k (Nat.le_of_lt l) h

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
