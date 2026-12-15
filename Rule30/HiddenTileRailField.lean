import Rule30.HiddenTileRailCheck

/-! The entire western half-line is the ordinary 26-period
carrier. No large predecessor calculation or period search
is needed for this permanent single bit. -/
namespace Rule30.HiddenTile.Rail
open Pace Pace.Piece
open Ruler (frame)

def Field (x : Row) (j : Int) (t : Nat) := ∀ i<j, x i=lane false t (i-j)
def label (b : Bool) := if b then seam else late
def State (x : Row) (j : Int) (b : Bool) := Field x j 0 ∧ (label b).On x j
def setHigh (x : Row) (j : Int) := Register.set x (j+11) true

variable {x : Row} {j : Int} {t : Nat} {b : Bool}

theorem display : ∀ b, ∀ i : Fin (label b).count, 11<(label b).width i.val ∧
    ((label b).value i.val).testBit 11=b := by decide +kernel

theorem State.bit (h : State x j b) : x (j+11)=b := by
  obtain ⟨_,i,l,q⟩ := h
  obtain ⟨f,g⟩ := display b ⟨i,l⟩
  exact (q _ f).trans g

theorem Field.last (h : Field x j 0) :
    Strip x (j-78) 78 (body middle 0) := by
  have z := Buffer.flat h 0
  exact z.1

theorem Field.cut (h : Field x j 0) : Field x (j-78) 0 := by
  intro i l
  rw [h _ (by omega),lane,lane,show (i-(j-78))%26=(i-j)%26 by omega]

theorem Field.hold (h : Field x j 0)
    (a : ∀ r, r<t → Strip (frame x r) j 2 (Buffer.idlePair r)) :
    Field (frame x t) j t := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    have z := ih (fun r l => a r (by omega))
    have g (i : Int) (l : i<j+2) : frame x t i=lane false t (i-j) := by
      by_cases c : i<j
      · exact z i c
      let k := (i-j).toNat
      have p := a t (by omega) k (by unfold k;omega)
      rw [show j+↑k=i by unfold k;omega,Buffer.idlePair,show (4:Nat)=2^2 by decide,
        Nat.testBit_mod_two_pow,decide_eq_true (by unfold k;omega : k<2),Bool.true_and] at p
      rw [lane,Int.emod_eq_of_lt (by omega) (by omega)]
      exact p
    intro i hi
    rw [advance,g _ (by omega),g _ (by omega),g _ (by omega),lane_next,
      show i+1-j=i-j+1 by omega,show i+2-j=i-j+2 by omega]

theorem atEnd (h : Field (frame x 68) (j-78) 68) (q : (label b).On (frame x 68) (j-78)) :
    State (run x 68) (j-10) b := by
  constructor
  · intro i l
    have z := h (i-68) (by omega)
    rw [frame,show i-68+↑(68:Nat)=i by omega,lane,clock,
      show i-68-(j-78)=i-(j-10) by omega] at z
    exact z
  have z := Buffer.place q
  rwa [show j-78+↑(68:Nat)=j-10 by omega] at z

end Rule30.HiddenTile.Rail
