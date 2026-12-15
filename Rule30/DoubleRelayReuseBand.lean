import Rule30.DoubleTapeBand
import Rule30.DoubleRelayGuardTape

/-! A width certificate for a pair of successive writes to the same
moving register. Single ticks can discard too many rays. The three-tick
bound accounts for forced outputs across a six-cell fringe. -/

namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler Plan.Packed

def put (x : Row) (i : Int) (v : Bool) : Row := fun j => if j=i then v else x j

@[simp] theorem putSelf (x : Row) (i : Int) : put x i (x i)=x := by
  funext j
  unfold put
  split <;> simp_all

def patch (b : Band) (i : Nat) (v : Bool) : Band :=
  if b.word.testBit i=v then b else b.flip i

def tri (b : Band) : Band :=
  if 6≤b.width then
    ⟨b.width-Packet.loss ((b.word >>> (b.width-6)) &&& 63),
      Packet.evolve (b.word &&& ones b.width) 3⟩
  else ⟨0,0⟩

def many (b : Band) : Nat → Band
  | 0 => b
  | n+1 => many (tri b) n

variable {b : Band} {x : Row}

theorem patched (h : b.Has x 0) (i : Nat) (v : Bool) :
    (patch b i v).Has (put x i v) 0 := by
  unfold patch
  split
  · rename_i same
    intro j hj
    rw [put,h j hj]
    split
    · rename_i e
      rw [show j=i by omega,same]
    rfl
  · rename_i diff
    intro j hj
    rw [put,h j hj,Band.flip,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : j=i
    · subst j
      simp only [Int.zero_add,if_pos rfl,decide_true]
      cases a : b.word.testBit i <;> cases v <;> simp_all
    simp [show (↑j:Int)≠↑i by omega,Ne.symm e]

theorem triple (h : b.Has x 0) : (tri b).Has (frame x 3) 0 := by
  have p : Packet.Has x 0 b.width b.word := fun i hi => (h i hi).symm
  unfold tri
  split
  · rename_i six
    have l : Packet.loss ((b.word >>> (b.width-6)) &&& 63) ≤ 6 :=
      (show ∀ v : Fin 64, Packet.loss v.val≤6 by decide +kernel)
        ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
    have t := p.three (m:=b.width-Packet.loss ((b.word >>> (b.width-6)) &&& 63))
      six (by omega)
    intro i hi
    rw [t i hi,frame,show (0:Int)+3+↑i=0+↑i+↑(3:Nat) by omega]
  intro i hi
  exact False.elim (Nat.not_lt_zero _ hi)

theorem triples (h : b.Has x 0) (n : Nat) :
    (many b n).Has (frame x (3*n)) 0 := by
  induction n generalizing x b with
  | zero => rw [Nat.mul_zero,Ruler.origin,many];exact h
  | succ n ih => rw [many,Nat.mul_succ,Nat.add_comm,Ruler.add];exact ih (triple h)

end Rule30.Two.Feedback.Five.OutPort.Reuse
