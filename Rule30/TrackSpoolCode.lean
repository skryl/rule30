import Rule30.TrackSpoolSingle

/-! The lane installer as an ordinary finite patch between fixed
period-five tails. No turn count, simulation outcome or source
classification is needed to construct the patch. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open Window
set_option Elab.async false

theorem cycle (z i : Int) : Pulse.base (z+pitch) i=Pulse.base z i := by
  unfold Pulse.base pitch
  apply decide_eq_decide.mpr
  omega

theorem exterior (z : Int) (b : Bool) (i : Int) (l : i<z-2 ∨ z+2<i) :
    lane z b i=Pulse.base z i := by
  change Window.start z (frame (some b)) i=_
  rw [Window.start,if_neg (by omega),if_neg (by omega)]

theorem west (z : Int) (w : Word) (i : Int) (l : i<z-2) :
    place z w i=Pulse.base z i := by
  cases w with
  | nil => rfl
  | cons b w => rw [place,if_pos (by omega),exterior _ _ _ (Or.inl l)]

theorem east (z : Int) (w : Word) (i : Int) (l : z+pitch*w.length-252≤i) :
    place z w i=Pulse.base z i := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons] at l
    rw [place,if_neg (show ¬i<z+3000 from by unfold pitch at *;omega),
      ih _ (by unfold pitch at *;omega),cycle]

def left : Period := ⟨[false,false,true,true,true],by decide⟩
def right : Period := ⟨[true,true,true,false,false],by decide⟩
def patch (bs : Word) := List.ofFn fun i : Fin (6000*bs.length) => place 252 bs i.val
def code : Encoding := ⟨left,right,fun _ => 0,patch⟩

theorem leftBit (n : Nat) : left.read n=decide (((253:Int)+↑n)%5<3) := by
  have h : ∀ j : Fin 5,left.bits.get j=decide (((253:Int)+↑j.val)%5<3) := by decide
  have g := h ⟨n%5,by omega⟩
  rw [show ((253:Int)+↑(n%5:Nat))%5=(253+↑n)%5 by omega] at g
  exact g

theorem rightBit (n : Nat) : right.read n=decide (((252:Int)-↑n)%5<3) := by
  have h : ∀ j : Fin 5,right.bits.get j=decide (((252:Int)-↑j.val)%5<3) := by decide
  have g := h ⟨n%5,by omega⟩
  rw [show ((252:Int)-↑(n%5:Nat))%5=(252-↑n)%5 by omega] at g
  exact g

theorem install (bs : Word) : code.row bs=place 252 bs := by
  funext i
  simp only [Encoding.row,code,patch,List.length_ofFn]
  split
  · rename_i l
    rw [leftBit,west _ _ _ (by omega),Pulse.base]
    apply decide_eq_decide.mpr
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [rightBit,east _ _ _ (by unfold pitch;omega),Pulse.base]
  apply decide_eq_decide.mpr
  omega

def signal : Detector := ⟨-2,[false,false,false],by decide⟩

theorem detects (x : Row) : signal.fires x ↔ Pulse.hit x := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  intro h i
  have l : i.val<3 := i.isLt
  rcases show i=⟨0,by decide⟩ ∨ i=⟨1,by decide⟩ ∨ i=⟨2,by decide⟩ from by
    rcases show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega with e|e|e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inl (Fin.ext e))
    exact Or.inr (Or.inr (Fin.ext e)) with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  exact h.2.2

end Rule30.TrackSpool.Lanes
