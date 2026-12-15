import Rule30.DoubleRelayChoiceEdit

/-!
A finite patch on a fixed alternating left exterior and a blank right
exterior. The tape zips the two unary inputs directly. The starting
instruction affects only the packet and never changes the padding.
-/
namespace Rule30.Two.Choice
open Feedback (args input args_input)
open Feedback.Wall Recurrent Recurrent.Line

def padding (x y : Nat) := Feedback.Pad.chooseDelay (words (max x y) x y)
def extent (x y : Nat) := distance (max x y) (padding x y)
def raw (x y : Nat) (g : Bool) := Feedback.seed (line (max x y) x y (padding x y)) (!g)
def install (x y : Nat) (g : Bool) := board (raw x y g) (max x y) (padding x y)

theorem compiled (x y : Nat) (g : Bool) :
    Ready (raw x y g) (max x y) x y g (padding x y) := by
  refine ⟨rfl,?_,Feedback.Pad.clears _,Feedback.Pad.residue _⟩
  have p := Feedback.start (line (max x y) x y (padding x y)) (!g)
  rw [Feedback.packet,Bool.not_not] at p
  exact p

theorem independent (x y : Nat) (i : Int) (h : i<6*↑(extent x y) ∨ 6*↑(extent x y)+102≤i) :
    install x y true i=install x y false i := by
  unfold install board place raw Feedback.seed
  unfold extent at h
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega)]

def row (w : List Bool) :=
  let (x,y,g) := args w
  install x y g

def width (w : List Bool) := extent (args w).1 (args w).2.1

def encoding := Feedback.patch Feedback.Parity.period (fun w => -66*↑(width w))
  (fun w => 72*width w+102) row

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  apply Feedback.patched
  · intro i hi
    let k := width w
    let j := (-66*(k:Int)-i-1).toNat
    have e : Feedback.Parity.period.read j=decide (j%2=0) := by
      have p : ∀ n : Fin Feedback.Parity.period.bits.length,
          Feedback.Parity.period.bits.get n=decide (n.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j Feedback.Parity.period.positive⟩
    let x := (args w).1
    let y := (args w).2.1
    let g := (args w).2.2
    change i< -66*k at hi
    change Feedback.Parity.period.read j=raw x y g (i-6*k)
    have p : Feedback.Pad.Fixed (line (max x y) x y (padding x y)) k := by
      have f := Feedback.Pad.finite (words (max x y) x y) (padding x y)
      rw [size,show Feedback.Pad.width (2*max x y) (padding x y)=extent x y by
        unfold Feedback.Pad.width extent distance;omega] at f
      exact f
    rw [e,raw,Feedback.seed,if_pos (by omega),p _ (by omega),stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change Feedback.seed _ _ (i-6*↑(width w))=false
    rw [Feedback.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x y : Nat) (g : Bool) : encoding.row (input x y g)=install x y g := by
  rw [encoding_row,row,args_input]

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x y g)) t) ↔
      t=13*extent x y+4 ∧ (x<y ∨ x=y ∧ g=decide (x%2=1)) := by
  rw [launch]
  exact (compiled x y g).alarm _

theorem sensitive (x : Nat) (g : Bool) (k : Nat) (l : k<x) (late : Bool) :
    let z := encoding.row (input x x g)
    detector.eventually (edit z x (padding x x) k late) ↔ ¬detector.eventually z := by
  dsimp only
  rw [launch]
  have h := (compiled x x g).decisive k (by omega) late
  simpa only [install,Nat.max_self] using h

end Rule30.Two.Choice
