import Rule30.DoubleTapeDispatchMachine

/-! Six ticks after the reply, the live gate lies at exactly the
same physical sites on every installation. The tag at site zero
therefore suffices to locate every future instruction. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Rule30.Two.Feedback
set_option Elab.async false

def Locked (x : Row) (q : Bool) :=
  ∃ t, First x 0 t q ∧ ∃ p, Live (Rule30.run x (t+16)) 8 q p

def B (x : Row) (t k : Nat) := !Rule30.run x (t+16+8*k) (282-8*k)
def A (x : Row) (t k : Nat) := Rule30.run x (t+16+8*k) (269-8*k)

variable {x y : Row} {j : Int} {q p : Bool} {n z : Nat}

theorem shiftFits (f : Fits x j n z) (d : Int) : Fits (shift x d) (j-d) n z := by
  intro i hi
  rw [shift,show j-d+i+d=j+i by omega,f i hi]

theorem shiftTail (h : Tail x j) (d : Int) : Tail (shift x d) (j-d) := by
  intro k
  induction k generalizing x j with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ,Direction.Cascade.Train,move,show j-d-16=j-16-d by omega]
    refine ⟨⟨shiftFits h.head.1 d,?_⟩,ih h.next⟩
    rw [shift,show j-16-d+17+d=j-16+17 by omega,h.head.2]

theorem Live.moved (h : Live y j q p) (d : Int) : Live (shift y d) (j-d) q p := by
  rw [Live,move,show j-d-16=j-16-d by omega]
  exact ⟨shiftFits h.1 _,shiftTail h.2.1 _,shiftFits h.2.2 _⟩

theorem Live.physical {t : Nat} (h : Live (frame x t) j q p) : Live (Rule30.run x t) (j+t) q p := by
  have e : shift (frame x t) (-t)=Rule30.run x t := by
    funext i
    rw [shift,frame,show i+ -↑t+t=i by omega]
  rw [←e,show j+t=j- -↑t by omega]
  exact h.moved _

theorem Live.absolute (h : Live y j q p) (k : Nat) :
    Live (Rule30.run y (8*k)) (j-8*k) q (cycle p k) := by
  have e := (h.run k).physical
  rwa [show edge j k+↑(8*k:Nat)=j-8*k by unfold edge;omega] at e

theorem Live.positions {t : Nat} (h : Live (Rule30.run x (t+16)) 8 q p) (k : Nat) :
    Live (Rule30.run x (t+16+8*k)) (8-8*k) q (cycle p k) := by
  rw [run_add]
  exact h.absolute k

theorem Live.observe {t : Nat} (h : Live (Rule30.run x (t+16)) 8 q p) (k : Nat) :
    A x t k=leftBit q (cycle p k) ∧ B x t k=rightBit q (cycle p k) ∧
    Rule30.run x (t+16+8*k) (255-8*k)=(!q) ∧ Rule30.run x (t+16+8*k) (270-8*k)=(!q) := by
  obtain ⟨a,b,u,v,_⟩ := (h.positions k).dual.1
  rw [first,show (8:Int)-8*k+261=269-8*k by omega] at a
  rw [second,show (8:Int)-8*k+274=282-8*k by omega] at b
  rw [enableA,show (8:Int)-8*k+247=255-8*k by omega] at u
  rw [enableB,show (8:Int)-8*k+262=270-8*k by omega] at v
  exact ⟨a,b,u,(Bool.not_not _).symm.trans (congrArg Bool.not v)⟩

theorem Live.test {t : Nat} (h : Live (Rule30.run x (t+16)) 8 q p) (k : Nat) :
    (B x t k || B x t (k+1))=q ∧ (A x t k || A x t (k+1))=(!q) := by
  obtain ⟨a,b,_⟩ := h.observe k
  obtain ⟨a',b',_⟩ := h.observe (k+1)
  rw [a,b,a',b',cycle]
  cases q <;> cases cycle p k <;> decide

theorem Code.locked (c : Code) (s : Five.State) : Locked (c.row s) (c.result s) := by
  let k := c.delay-c.duration
  have lo : 608≤k := by
    have h := c.enough
    unfold span at h
    unfold k
    omega
  obtain ⟨p,f,_⟩ := (c.dispatch s).2 k lo
  rw [opening,←Ruler.add] at f
  have g := f.physical
  refine ⟨_,(c.answer s).1,p,?_⟩
  rw [show edge (output c.duration c.delay) k+↑(8*c.duration+(8*k+7):Nat)=8 by
        unfold output edge k at *;omega,
      show 8*c.duration+(8*k+7)=8*c.delay-9+16 by unfold k at *;omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
