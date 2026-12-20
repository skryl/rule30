import Rule30.TrackSpoolSecondOrbit
import Rule30.TrackSpoolClear

/-! Mount the second carry on the common unmodified stock board.
For the physical geometry use M=2r+5. The data bit of each
twenty-M-site lane remains at the old center minus two. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def top (z : Int) (r : Nat) := z+↑(width r)
def load (z : Int) (r : Nat) (bs : Word) := Clear.board z (2*r+5) bs

variable {z : Int} {r : Nat} {b : Bool} {x : Row} {bs : Word}

theorem stockView (h : ∀i : Nat,i<width r → x (z-i)=decide (i%5<3)) :
    Cross.view x 0 z (width r)=Cross.fill stock r := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    have a : Cross.view x 0 z 20=stock := by
      apply Cross.see x 0 z stock
      intro j v
      have g : ∀ i : Fin 20,stock[i.val]?=some (decide (i.val%5<3)) := by decide +kernel
      rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,h _ (by
        change j<20 at v;unfold width;omega)]
      exact g ⟨j,v⟩
    rw [show width (r+1)=20+width r by unfold width;omega,Cross.collect,a,
      Cross.fill,ih]
    intro i l
    rw [show z-↑(20:Nat)-↑i=z-↑(20+i:Nat) by omega,h _ (by unfold width at *;omega),
      show (20+i)%5=i%5 by omega]

theorem first (z : Int) (r : Nat) (b : Bool) (bs : Word) :
    Cross.view (load z r (b::bs)) 0 (top z r) (span r)=lane r b := by
  have localBit (i : Int) (a : z-↑(span r)<i) :
      load z r (b::bs) i=if i=z-2 then b else Pulse.base z i := by
    rw [load,Clear.head _ _ _ _ _ (by unfold span at a;omega)];rfl
  rw [show span r=width r+(100+width r) by unfold span width;omega,
    Cross.collect,show top z r-↑(width r)=z by unfold top;omega,Cross.collect,lane]
  have start : Cross.view (load z r (b::bs)) 0 (top z r) (width r)=Cross.fill stock r := by
    apply stockView
    intro i l
    rw [top,localBit _ (by omega),if_neg (by omega),Pulse.base]
    apply decide_eq_decide.mpr
    unfold width;omega
  have data : Cross.view (load z r (b::bs)) 0 z 100=core b := by
    apply Cross.see _ 0 z (core b)
    intro i l
    change i<100 at l
    have a : ∀ c : Bool,∀ j : Fin 100,(core c)[j.val]?=
        some (if j.val=2 then c else decide (j.val%5<3)) := by decide +kernel
    rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,localBit _ (by unfold span;omega),a b ⟨i,l⟩]
    dsimp only
    split <;> split <;> first | rfl | omega | skip
    rw [Pulse.base]
    congr 1
    apply decide_eq_decide.mpr;omega
  rw [start,data]
  congr 2
  apply stockView
  intro i l
  rw [localBit _ (by unfold width span at *;omega),if_neg (by omega),Pulse.base]
  apply decide_eq_decide.mpr;omega

theorem fits (z : Int) (r : Nat) (bs : Word) : Fits (load z r bs) (top z r) r bs := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    rw [Fits,ribbon,List.flatMap_cons,List.length_append,space,Cross.collect,first,←ribbon]
    have a (x y : Row) (j : Int) (m : Nat) (e : ∀i,i≤j → x i=y i) :
        Cross.view x 0 j m=Cross.view y 0 j m := by
      induction m generalizing j with
      | zero => rfl
      | succ m h =>
        rw [Cross.view,Cross.view,h _ (fun i l => e _ (by omega)),Cross.raw,Cross.raw,run,run,
          Int.natCast_zero,Int.add_zero,e _ (by omega)]
    rw [a _ (load (z-↑(span r)) r bs) _ _ (by
      intro i l
      apply Clear.highSide
      unfold span top width at *;omega),
      show top z r-↑(span r)=top (z-↑(span r)) r by unfold top;omega,ih]

theorem east (z : Int) (r : Nat) (bs : Word) : Front.East (load z r bs) (top z r) := by
  intro i h
  rw [load,Clear.east _ _ _ _ (by unfold top at h;omega),Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold top width;omega

theorem ordinary {e : Nat} (h : Count.fits .none bs) (a : span r*bs.length≤e) (z : Int) :
    Live (load z r bs) (time e) (top z r) .none r bs :=
  live (east _ _ _) (fits _ _ _) h a

end Rule30.TrackSpool.Second
