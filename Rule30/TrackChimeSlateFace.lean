import Rule30.TrackChimeSnapFinite

/-! An instantaneous four-cell detector. Three cells to the east
predict the fourth on every phase of the protected western half.
A disagreement at the rightmost changed cell reverses the test. -/
namespace Rule30.TrackChime.Slate
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 500000

def test (a b c d : Bool) := a ^^ (d && !(b ^^ c))
def face (x : Row) (n : Nat) := test (x (↑n-5)) (x (↑n-2)) (x (↑n-1)) (x ↑n)

def phase (t : Nat) (x : Int) := Flare.bit (18+x+39*↑t)

theorem loop (t : Nat) (x : Int) : phase t x=phase (t%11) x := by
  apply Flare.same
  omega

open Center.Masks (full full_bit zeroes zeroes_bit)

def choices (b : Bool) := if b then zeroes 9 0 ^^^ full 9 else zeroes 9 0

theorem chart (t : Nat) (v : Nat) (l : v<2^9) (h : (Flare.shield (t%11)).testBit v=true) :
    test (phase t (-5)) (phase t (-2)) (phase t (-1)) (v.testBit 0)=false := by
  have f (i : Fin 11) (b : Bool) :
      (Flare.shield i.val &&& choices b)≠0 →
        test (phase i.val (-5)) (phase i.val (-2)) (phase i.val (-1)) b=false := by
    decide +revert +kernel
  rw [loop t (-5),loop t (-2),loop t (-1)]
  refine f ⟨t%11,by omega⟩ _ ?_
  have e : (choices (v.testBit 0)).testBit v=true := by
    cases z : v.testBit 0 <;>
      simp [choices,Nat.testBit_xor,full_bit,l,zeroes_bit (by decide : 0<9) l,z]
  have g : (Flare.shield (t%11) &&& choices (v.testBit 0)).testBit v=true := by
    rw [Nat.testBit_and,h,e];rfl
  intro y
  rw [show Flare.shield (t%11) &&& choices (v.testBit 0)=0 from y] at g
  simp at g

theorem background (x : Row) (t : Nat) :
    face (run (Short.install x) t) 0=false := by
  have h := ((Short.plate x).keep (by decide) t).2
  rw [Nat.zero_add] at h
  have z := chart t _ (Center.Reverse.short _ _ _) h
  rw [Center.word_bit _ _ (by decide)] at z
  rw [face,Short.west _ _ _ (by decide),Short.west _ _ _ (by decide),
    Short.west _ _ _ (by decide)]
  exact z

variable {x : Row} {k : Int} {n u : Nat} {b : Bool}

theorem feedback (h : Pulse.Signal (Short.install x) n k b) (d : k+↑u= -5) :
    face (run (Short.install x) (n+u)) n=b := by
  let y := Short.install x
  have r (v : Int) (g : k+↑u<v) : run y (n+u) (↑n+v)=run y u v := by
    have a := Ruler.same (a:=k+1) (x:=Ruler.frame y n) (y:=y)
      (fun i f => h.2 i (by omega)) u (v-↑u) (by omega)
    rw [←Ruler.add,Ruler.frame,Ruler.frame,Int.sub_add_cancel] at a
    rw [show ↑n+v=v-↑u+↑(n+u:Nat) by omega]
    exact a
  have v := Pulse.edge h u
  rw [d,show Pulse.column n k u=↑n-5 by unfold Pulse.column;omega] at v
  change face (run y (n+u)) n=b
  rw [face,v,show ↑n-2=↑n+(-2:Int) by omega,show ↑n-1=↑n+(-1:Int) by omega,
    r _ (by omega),r _ (by omega),show run y (n+u) ↑n=run y u 0 from r 0 (by omega)]
  have m : test (run y u (-5)) (run y u (-2)) (run y u (-1)) (run y u 0)=false :=
    background x u
  have g (a c d e : Bool) (l : test a c d e=false) : test (a ^^ b) c d e=b := by
    cases b <;> cases a <;> cases c <;> cases d <;> cases e <;> first | rfl | contradiction
  exact g _ _ _ _ m

end Rule30.TrackChime.Slate
