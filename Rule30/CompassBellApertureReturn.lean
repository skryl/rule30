import Rule30.CompassBellApertureReturnRun

/-!
A three-literal comparison returns together with one of its
operands after each four-stage turn. There is no pause or restart
between turns. A single change of an operand copy during any
turn reverses the answer of the continuously armed detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Return

open Watched (alarm flip)
open Watched.Control.Twelve
open Watched.Control.Twelve.Stagger.Return
open Reuse (Decision mark criterion)

def payload (x y z : Bool) :=
  0x6655 ||| (x.toNat <<< 1) ||| (y.toNat <<< 19) ||| (z.toNat <<< 11)

def row (n : Nat) (x y z : Bool) := line 5 (n+1) (payload x y z)
def data (b : List Bool) := payload (b[0]?.getD false) (b[1]?.getD false) (b[2]?.getD false)
def compiled (n : Nat) := code 5 (n+1) data

theorem realizes (n : Nat) (x y z : Bool) :
    (compiled n).row [x,y,z]=row n x y z := installed 5 (n+1) data [x,y,z] (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem enters : ∀ x y z : Bool, Enters 5 (payload x y z) x (mark x y z) := by
  unfold Enters Stagger.Word
  decide +kernel

theorem literals (n : Nat) (x y z : Bool) :
    let s := row n x y z
    let d := 4*(n+1)+5
    s (site d 1)=x ∧ s (site d 19)=y ∧ s (site d 11)=z ∧
    flip s (site d 1)=row n (!x) y z ∧
    flip s (site d 19)=row n x (!y) z ∧
    flip s (site d 11)=row n x y (!z) := by
  have c : ∀ p q r : Bool,
      let w := payload p q r
      w.testBit 1=p ∧ w.testBit 19=q ∧ w.testBit 11=r ∧
      w ^^^ 2^1=payload (!p) q r ∧ w ^^^ 2^19=payload p (!q) r ∧
      w ^^^ 2^11=payload p q (!r) := by decide +kernel
  obtain ⟨a,b,d,e,f,g⟩ := c x y z
  simp only [row,line,Stagger.Return.read,edit,a,b,d,e,f,g,and_self]

private def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => Watched.tick false (evolve w n)

private theorem local_bits (s : Row) (d w : Nat) (a : ∀ i, s (site d i)=w.testBit i)
    (t i : Nat) (b : t≤i) : run s t (site d i)=(evolve w t).testBit i := by
  induction t generalizing i with
  | zero => exact a i
  | succ t ih =>
    obtain ⟨j,rfl⟩ : ∃j,i=j+1 := ⟨i-1,by omega⟩
    rw [run,step,evolve,Watched.tick_next,
      show site d (j+1)-1=site d j by unfold site;omega,
      show site d (j+1)+1=site d (j+2) by unfold site;omega,
      ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]

theorem early (n : Nat) (x y z : Bool) :
    let t := run (row n x y z) 15
    let d := 4*(n+1)
    t (site d 60)=x ∧ t (site d 68)=(x ^^ z) ∧ t (site d 82)=(y ^^ z) ∧
    t (site d 71)=(t (site d 68) && t (site d 82)) ∧ t (site d 71)=mark x y z := by
  have c : ∀ p q r : Bool,
      let w := evolve (pack 5 (payload p q r)) 15
      w.testBit 60=p ∧ w.testBit 68=(p ^^ r) ∧ w.testBit 82=(q ^^ r) ∧
      w.testBit 71=(w.testBit 68 && w.testBit 82) ∧ w.testBit 71=mark p q r := by decide +kernel
  have a (i : Nat) : row n x y z (site (4*(n+1)) i)=(pack 5 (payload x y z)).testBit i := by
    rw [row,line,Stagger.start,combine,site,launchBits,Watched.Control.right,
      ←Nat.testBit_shiftRight,extract]
  dsimp only
  rw [local_bits _ _ _ a 15 60 (by decide),local_bits _ _ _ a 15 68 (by decide),
    local_bits _ _ _ a 15 82 (by decide),local_bits _ _ _ a 15 71 (by decide)]
  exact c x y z

theorem normal (n : Nat) (x y z : Bool) :
    Decision (row n x y z) (358+120*n) (mark x y z) := by
  have a := (enters x y z).result (n+1)
  rw [show duration 5 (n+1)=358+120*n by unfold duration Stagger.Return.clock;omega] at a
  exact a

theorem alarm_iff (n : Nat) (x y z : Bool) :
    alarm.eventually ((compiled n).row [x,y,z]) ↔ x=y ∧ y≠z := by
  rw [realizes,←criterion]
  exact (enters x y z).eventual _

theorem repeated (j k : Nat) (x y z : Bool) :
    let s := row (j+k) x y z
    let t := run s (clock 5 j)
    let v := mark x y z
    Position t (4*k+4) x v ∧
    Position (run t 30) (4*k+3) (!x) (v ^^ x) ∧
    Position (run t 60) (4*k+2) x (!v) ∧
    Position (run t 90) (4*k+1) (!x) (!(v ^^ x)) ∧
    Position (run t 120) (4*k) x v := (enters x y z).stages j k

theorem reversed (j k : Nat) (x y z : Bool) :
    let s := row (j+k) x y z
    let t := run s (clock 5 j)
    let v := mark x y z
    let w := altered t (4*(k+1)) x v
    t (site (4*(k+1)) 17)=(!x) ∧ t (site (4*(k+1)) 21)=x ∧
    w (site (4*(k+1)) 22)=x ∧ w (site (4*(k+1)) 35)=v ∧
    Position (run w 120) (4*k) x (!v) ∧
    Decision w (120*(k+1)+88) (!v) ∧
    (alarm.eventually w ↔ ¬alarm.eventually s) := by
  obtain ⟨a,b,c,d,_,e,_,f⟩ := (enters x y z).live j k
  exact ⟨a,b,c,d,e,f,(enters x y z).opposite j k⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Return
