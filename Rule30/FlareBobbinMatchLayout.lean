import Rule30.FlareBobbinMatch

/-! The two operands toggle disjoint tracks. The complete raw input is also copied into a separate eastern section of the initial row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open ForwardLoom.Bobbin.Machine (Wire)
open Pulse (Word)
open Center.Reverse (word)
open Center (word_bit)
open Fast (Clock Top)
open Port (Rest)
open Resend (opened)
open Resend.Train (packet)
set_option Elab.async false
variable {i j k t r n : Nat} {x : Row} {a : Int} {w : Word} {u v : Bool}

/-- A complete Flare period beginning at an ordinary entrance. -/
def plain : Nat := 0x1cdcca43cbe710b5bcb4841f4627477be478

/-- Independent disjoint toggles. Each is controlled by just one operand. -/
def tile (u v : Bool) :=
  (plain ^^^ (if u then 0x4000 else 0)) ^^^ (if v then 0x841800 else 0)

def stripe (w : Word) (k : Nat) :=
  tile (decide (k=(lengths w).1)) (decide (k=(lengths w).2))

def pad (w : Word) := 143*((lengths w).1+(lengths w).2+1)

def field (w : Word) : Row := fun i =>
  let h := (i-site 0).toNat
  if h<pad w then (stripe w (h/143)).testBit (h%143)
  else w[h-pad w]?.getD false

def fuel (w : Word) := Center.Reverse.word (field w) (site 0) (pad w+w.length)
def board (w : Word) := Rounds.install 0 (fuel w)
def code := Rounds.code 0 fuel

theorem place (w : Word) : code.row w=board w := Rounds.encoded ..

theorem top (w : Word) : Top (board w) (site 0) (fuel w) := Rounds.initial 0 _

theorem read (l : k<pad w+w.length) :
    board w (site 0+↑k)=field w (site 0+↑k) := by
  rw [top w k,fuel,word_bit _ _ l]

theorem literal (l : k<w.length) :
    board w (site 0+↑(pad w+k:Nat))=w[k] := by
  rw [read (by omega),field]
  rw [show (site 0+↑(pad w+k:Nat)-site 0).toNat=pad w+k by omega,
    if_neg (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem l]
  rfl

theorem installed (h : k≤(lengths w).1+(lengths w).2) (b : i<143) :
    board w (site (11*k)+↑i)=(stripe w k).testBit i := by
  rw [show site (11*k)+↑i=site 0+↑(143*k+i:Nat) by unfold site;omega]
  have l : 143*k+i<pad w := by unfold pad;omega
  rw [read (by omega),field]
  rw [show (site 0+↑(143*k+i:Nat)-site 0).toNat=143*k+i by omega,if_pos l,
    show (143*k+i)/143=k by omega,show (143*k+i)%143=i by omega]

theorem pins (h : k≤(lengths w).1+(lengths w).2) :
    (board w (site (11*k)+14)≠plain.testBit 14 ↔ k=(lengths w).1) ∧
    (board w (site (11*k)+11)≠plain.testBit 11 ↔ k=(lengths w).2) := by
  have e : ∀ a b,(tile a b).testBit 14≠plain.testBit 14 ↔ a=true := by decide +kernel
  have f : ∀ a b,(tile a b).testBit 11≠plain.testBit 11 ↔ b=true := by decide +kernel
  rw [show site (11*k)+14=site (11*k)+↑(14:Nat) from rfl,
      show site (11*k)+11=site (11*k)+↑(11:Nat) from rfl,installed h (by decide),
      installed h (by decide),stripe,e,f,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem blank (i : Int) (h : i≥site 0+↑(pad w+w.length:Nat)) : board w i=false := by
  rw [board,Rounds.install,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def clock (w : Word) := Rounds.clock 0 (fuel w) 0 (pad w+w.length) (age 0 (scan 0 w)) (by
  intro i hi
  change Ruler.frame (board w) 1 i=board w i
  rw [Ruler.frame,run,Rule30.step,run,blank _ hi,blank _ (by omega),
    blank _ (by omega),blank _ (by omega)]
  rfl)

theorem moving (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source w) ↔ stopped (clock w) :=
  halt w rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
