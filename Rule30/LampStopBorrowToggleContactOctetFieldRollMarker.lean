import Rule30.LampStopBorrowToggleContactOctetFieldRollAction

/-!
A stationary marker for any chosen positive number of full returns.
Only the eastern half-line is needed to prove absence at earlier
ticks. Its repeating stock cannot satisfy both outer taps. The last
192 ticks are a fixed calculation independent of the data.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8500

def Marker (z : Row) (r : Int) := Has z (9+r) 8 0x59 ∧ z (29+r)=false

variable {v : Row} {n t : Nat}

private def patch := 0x279ef279ef279ef279ef279ef279ef279ef279ef279ef279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd
private def base := 0x279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd
private theorem same : ∀i : Fin 212,patch.testBit i.val=base.testBit i.val := by
  decide +kernel
private theorem tails : ∀i : Fin 392,212≤i.val →
    patch.testBit i.val=patch.testBit (i.val-20) := by
  decide +kernel
private theorem absent : ∀s : Fin 192,
    ((Packet.evolve patch s.val >>> (192-s.val))%2^8)≠0x59 := by
  decide +kernel

private theorem grow (h : Has v 9 212 base) (e : periodic v) : Has v 9 392 patch := by
  intro i l
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i<212
    · exact (same ⟨i,a⟩).trans (h i a)
    have g : patch.testBit i=patch.testBit (i-20) := tails ⟨i,l⟩ (by simp only;omega)
    rw [g,ih (i-20) (by omega) (by omega),
      show 9+↑i=(9+↑(i-20:Nat)+20:Int) by omega,e _ (by omega)]

private theorem near (h : Has v 9 212 base) (e : periodic v) (l : t<192) :
    ¬Marker (frame v t) (↑(192-t:Nat)) := by
  intro p
  apply absent ⟨t,l⟩
  have g := Dial.advance (b:=192-t+8) (grow h e) t (by omega)
  change (Packet.evolve patch t >>> (192-t))%2^8=0x59
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases u : i<8
  · rw [decide_eq_true u,Bool.true_and,g _ (by omega),p.1 _ u]
    congr 1
    omega
  rw [decide_eq_false u,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x59<2^8)
    (Nat.pow_le_pow_right (by decide) (by omega : 8≤i)))).symm

private theorem far (e : periodic v) (r : Int) (l : 192≤r) : ¬Marker v r := by
  intro h
  have c := h.1 0 (by decide)
  have b := h.2
  rw [show 29+r=9+r+20 by omega,e _ (by omega)] at b
  rw [Int.natCast_zero,Int.add_zero,b] at c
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

theorem early (w : Row) (b x y : Bool) (u : 0<n) (l : t<time n) :
    ¬Marker (frame (board w b true x y) t) (↑(time n)-↑t) := by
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

theorem contact (w : Row) (b x y : Bool) (n : Nat) :
    Marker (frame (board w b true x y) (time n)) 0 := by
  have q := (atPhase w b x y n).1
  change Marker (phase w b x y n) 0
  constructor
  · intro i l
    rw [q _ (by omega)]
    exact (by decide +kernel : ∀i : Fin 8,
      (0x59 : Nat).testBit i.val=Endless.stock (9+0+↑i.val)) ⟨i,l⟩
  rw [q _ (by decide)]
  rfl

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
