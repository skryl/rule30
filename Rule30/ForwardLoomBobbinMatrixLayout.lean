import Rule30.ForwardLoomBobbinMatrixSource

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Stripe (input)

def pack (a b c d e : Bool) : Mask :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat)%32,by omega⟩
def group (w : Word) (j : Nat) :=
  pack (input w (5*j)) (input w (5*j+1)) (input w (5*j+2))
    (input w (5*j+3)) (input w (5*j+4))
def sentinel (w : Word) := w.length/5+1
def loadedAt (w : Word) (j : Nat) : Mask := if j=sentinel w then 8 else group w j
def entry (i : Int) := (i-528).toNat/533
def roof (w : Word) := post (w.length/5+3)
def root (w : Word) := roof w+1+↑(w.length%5)
def layer (w : Word) (i : Int) := patch (entry i) (loadedAt w (entry i)) i
def board (w : Word) : Row := fun i =>
  if i<roof w then layer w i
  else if i<root w then decide (i=roof w)
  else Port.header.testBit (i-root w).toNat

theorem putBack : ∀a b c d e : Bool,∀r : Fin 5,
    mark (pack a b c d e) r.val=[a,b,c,d,e][r.val]! := by decide +kernel

theorem get (w : Word) (j : Nat) (r : Fin 5) : mark (group w j) r.val=input w (5*j+r.val) := by
  rw [group,putBack]
  match r with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl

theorem distinct : ∀m n : Mask,(∀r : Fin 5,mark m r.val=mark n r.val) → m=n := by
  decide +kernel

theorem away (w : Word) (i : Int) (l : i<528) : board w i=Stripe.base i := by
  rw [board,if_pos (by unfold roof post;omega),layer,patch,
    missing _ _ (.inl (by unfold post;omega)),Bool.xor_false]

def pos (j : Nat) := post (j/5)+↑(cell (j%5))

theorem plain {w : Word} {j : Nat} (l : j<w.length) : board w (pos j)=w[j] := by
  let r : Fin 5 := ⟨j%5,by omega⟩
  obtain ⟨a,b,_,d,e⟩ := contacts r
  change board w (post (j/5)+↑(cell r.val))=_
  have s : entry (post (j/5)+↑(cell r.val))=j/5 := by unfold entry post;omega
  rw [board,if_pos (by unfold roof post;omega),layer,s,patch,loadedAt,if_neg (by unfold sentinel;omega),
    stockAt _ _ (by omega),d,show (post (j/5)+↑(cell r.val)-post (j/5)).toNat=cell r.val by omega,
    e,get,show 5*(j/5)+r.val=j by unfold r;dsimp;omega,Stripe.input,List.getElem?_eq_getElem l]
  simp

theorem blankEast (w : Word) (i : Int) (h : root w+21≤i) : board w i=false := by
  have u : roof w<root w := by unfold root;omega
  rw [board,if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : Port.header<2^21)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.ForwardLoom.Bobbin.Matrix
