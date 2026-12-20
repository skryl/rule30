import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapLane

/-!
Move the probed high lane to the western edge, preserving the other
source addresses. Replace its old input by a fixed zero. The western
lane is the only location containing the selected input byte. All
continuation stock is independent of the input word.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open Ruler (frame)
open StripPlan.Ring (Regular)
set_option maxHeartbeats 940000
set_option maxRecDepth 5200

def port (P : Word) (r m a i : Nat) : Int := if a=i then -8 else Reel.atLane P r m i
def bit (w : Word) (a : Nat) := w[a]?.getD false
def command (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) := Reel.codes P a 0 r (D.ops a)
def board (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) : Row := fun z =>
  if z< -8 then west (command P r D a) n (-9-z).toNat else
  if z<0 then (letter (bit w a)).testBit (z+8).toNat else
  Reel.board P r D (w.set a false) z
def Bank (x : Row) (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) :=
  ∀i b,(Reel.padded w r)[i]?=some b →
    Reel.Lane x (port P r D.width a i) P i 0 r b (D.ops i)

variable {x : Row} {P w : Word} {r i a n : Nat} {b : Bool} {D : Reel.Plan}

theorem western (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) :
    Lane (board P r D a n w) (-8) P a 0 r (bit w a) (D.ops a) n := by
  constructor
  · rw [Pass.initial]
    intro i l
    rw [board,if_neg (by omega),if_pos (by omega),show ((-8:Int)+↑i+8).toNat=i by omega]
    rfl
  apply mount _ (wide P a r (D.ops a))
  intro i
  rw [board,if_pos (by omega),show (-9-((-8:Int)-1-↑i)).toNat=i by omega]
  rfl

theorem agree (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat)
    (w : Word) {i : Int} (h : 0≤i) :
    board P r D a n w i=Reel.board P r D (w.set a false) i := by
  rw [board,if_neg (by omega),if_neg (by omega)]

theorem own (h : (Reel.padded w r)[i]?=some b) : bit w i=b := by
  rw [Reel.padded] at h
  by_cases z : i<w.length
  · rw [List.getElem?_append_left z] at h
    rw [bit,h]
    rfl
  rw [List.getElem?_append_right (by omega),List.getElem?_replicate] at h
  split at h
  · rw [bit,List.getElem?_eq_none (by omega),←Option.some.inj h]
    rfl
  contradiction

theorem keep (e : a≠i) (h : (Reel.padded w r)[i]?=some b) :
    (Reel.padded (w.set a false) r)[i]?=some b := by
  rw [Reel.padded] at h ⊢
  by_cases g : i<w.length
  · rw [List.getElem?_append_left (by simp [g]),List.getElem?_set_ne e]
    rwa [List.getElem?_append_left g] at h
  rw [List.getElem?_append_right (by simp;omega),List.length_set]
  rwa [List.getElem?_append_right (by omega)] at h

theorem installed (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) :
    Bank (board P r D a n w) P r D a w := by
  intro i b e
  rw [port]
  split
  next h =>
    subst i
    rw [←own e]
    exact (western P r D a n w).original
  next h =>
    have g := Reel.installed P (w.set a false) r D i b (keep h e)
    have pos : (0:Int)≤↑(Reel.pitch P r D.width)*↑i := Int.mul_nonneg (by omega) (by omega)
    constructor
    · intro k l
      rw [agree _ _ _ _ _ _ (by unfold Reel.atLane;omega)]
      exact g.1 k l
    intro k l
    have v : k<Reel.span P r D.width := by
      rw [Reel.size,D.size] at l
      exact l
    rw [agree _ _ _ _ _ _ (by unfold Reel.atLane;omega)]
    exact g.2 k l

theorem tails (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) :
    ∃m d,0<d ∧ ∀w : Word,∀i : Nat,
      board P r D a n w (-9-↑(m+i+d:Nat))=board P r D a n w (-9-↑(m+i:Nat)) ∧
      board P r D a n w (↑((Reel.padded w r).length*Reel.pitch P r D.width:Nat)+↑i)=false := by
  obtain ⟨m,d,p,v⟩ := regular (command P r D a) n
  refine ⟨m,d,p,?_⟩
  intro w i
  constructor
  · rw [board,board,if_pos (by omega),if_pos (by omega),
      show (-9-(-9-↑(m+i+d:Nat):Int)).toNat=m+i+d by omega,
      show (-9-(-9-↑(m+i:Nat):Int)).toNat=m+i by omega]
    exact v _ (by omega)
  rw [agree _ _ _ _ _ _ (by omega)]
  apply Reel.exterior
  right
  simp only [Reel.padded,List.length_append,List.length_set]
  omega

theorem support (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word)
    (d : Bool) (i : Int) (h : i≠-2) (e : i≠-1) :
    board P r D a n (w.set a d) i=board P r D a n w i := by
  rw [board,board,List.set_set]
  split
  · rfl
  split
  · have g : ∀u v : Bool,∀k : Fin 6,(letter u).testBit k.val=(letter v).testBit k.val :=
      by decide
    exact g _ _ ⟨(i+8).toNat,by omega⟩
  rfl

theorem Bank.get (h : Bank x P r D a w) (g : w[i]?=some b) :
    Reel.Lane x (port P r D.width a i) P i 0 r b (D.ops i) :=
  h i b (by rw [Reel.padded,List.getElem?_append_left (Reel.inside _ g),g])

theorem Bank.spare (h : Bank x P r D a w) (g : i≤Burst.padding r) :
    Reel.Lane x (port P r D.width a (w.length+i)) P (w.length+i) 0 r false
      (D.ops (w.length+i)) :=
  h (w.length+i) false (by rw [Reel.padded,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by rw [List.length_replicate];omega),
    List.getElem_replicate])

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
