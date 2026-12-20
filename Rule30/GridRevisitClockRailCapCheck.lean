import Rule30.GridRevisitClockRailWide
import Rule30.HiddenTileRestartInverse

/-!
A finite ending of the 713-ray field. If the front has not arrived
before the closing window, the unaltered clock meets a patch which
restores a permanent alternating half-line. The last sixteen cells
of the detector are excluded at all 218 ports throughout the closure.
-/
namespace Rule30.Grid.Revisit.ClockRail.Cap
open HiddenTile (Strip tick)
open Plan.Packed (ones ones_bit)
open HiddenTile.Restart (Past Bar)
open Wide (rings)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 1500

def stamp := 0x1e4a79babc8f700d2dac81197f658a32fec0ac749403411daf014f36d7809e6daf0130d34bfac81197f6588d2feb20465fd8158e92860f6575e02cd7f9fea855ec2088efd4f1c71df04617469e0fda679e0c5266ab82f673b69383e7df615a57a9a27e08744c3248e344af851eb86ab2b4ea77df276420a7a98b534c44171e5ad05155d884e1fa5b45adc16beb3cdaf09e35555555555555555555555555555555555555555555555555555555555
def endWord := 0x15555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
def wanted (b : Bool) (i : Nat) := face (if b then 15-i else i)
def differences (w l : Nat) (b : Bool) : Nat → Nat
  | 0 => 0
  | i+1 => differences w l b i ||| ((w >>> i) ^^^ (if wanted b i then ones l else 0))
def clear (w l : Nat) (b : Bool) := (differences w l b 16 &&& ones l)==ones l

theorem excludes {w l j : Nat} {b : Bool} (h : clear w l b=true) (a : j<l) :
    ¬∀i,i<16 → w.testBit (j+i)=wanted b i := by
  intro bad
  have y (i : Nat) (z : i≤16) : (differences w l b i).testBit j=false := by
    induction i with
    | zero => simp [differences]
    | succ i ih =>
      rw [differences,Nat.testBit_or,ih (by omega),Bool.false_or,Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm i j,bad _ (by omega)]
      cases wanted b i <;> simp [a]
  have e := congrArg (fun x : Nat=>x.testBit j) (beq_iff_eq.mp h)
  dsimp only at e
  rw [Nat.testBit_and,y _ (by decide),ones_bit,decide_eq_true a] at e
  contradiction

theorem quiet : ∀t : Fin 15,clear (twice t.val) 713 false=true := by decide +kernel

theorem cold {t r : Nat} (h : ∀u,u<16 → idle t (r+u)=face u) : False := by
  apply excludes (quiet ⟨t%15,by omega⟩) (show r%713<713 by omega)
  intro i l
  rw [twice_read _ _ (by omega),phase,show (r%713+i)%713=(r+i)%713 by omega]
  exact h i l

def check (w : Nat) : Nat → Bool
  | 0 => w%2^929==endWord
  | k+1 => clear (w >>> (697+k)) 218 true && check (tick w) k

set_option maxHeartbeats 24000000 in
theorem verified : check stamp 232=true := by decide +kernel

theorem east : ∀u : Fin 464,stamp.testBit (929+u.val)=idle 8 (711-u.val) := by
  decide +kernel

theorem west : ∀u : Fin 233,stamp.testBit u.val=decide (u.val%2=0) := by
  decide +kernel

theorem wall : ∀u : Fin 929,endWord.testBit u.val=decide (u.val%2=0) := by
  decide +kernel

end Rule30.Grid.Revisit.ClockRail.Cap
