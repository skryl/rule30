import Rule30.TrackChimeFanInCapacity

namespace Rule30.TrackChime.FanIn
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (U bank S Room encode output sel train spread retries)

/-! The literal row is a direct instance of the same Rally
contact array, with every activation encoded as a balanced pair. -/

open Rally (lead trailer)
def east (m r : Nat) (v : Word) := TrackUniform.row U (input m r v)
def install (m r : Nat) (v : Word) : Row := fun i =>
  if i<15 then Steer.base i else east m r v (i-15)

variable (m r : Nat) (v : Word)

theorem header (h : Size v.length m r) :
    (TrackOrigin.literal (Latch.table U)).data (TrackUniform.pack (input m r v))=
      lead ++ (input m r v ++ trailer) := by
  rw [TrackUniform.layout,TrackUniform.pack,pad _ _ _ h]
  simp only [lead,trailer,show List.replicate 5 false=[false,false,false,false,false] by rfl,
    List.append_assoc,List.cons_append,List.nil_append]

theorem literal (h : Size v.length m r) (i : Nat) :
    east m r v i=((lead ++ (input m r v ++ trailer))[i]?).getD false := by
  rw [east,TrackUniform.row,Encoding.row,←header _ _ _ h]
  simp only [show (TrackOrigin.literal (Latch.table U)).start _=0 by rfl,
    if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i by rfl]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact (show ∀k,(TrackOrigin.literal (Latch.table U)).right.read k=false from fun k =>
    by simp [TrackOrigin.literal,Watched.code,Period.read]) _

theorem west (h : Size v.length m r) (i : Int) (l : i<23) :
    install m r v i=Steer.base i := by
  rw [install]
  split
  · rfl
  rw [show i-15=↑(i-15).toNat by omega,literal _ _ _ h,
    List.getElem?_append_left (show (i-15).toNat<lead.length by change _<8;omega)]
  have t : ∀a : Fin 8,(lead[a.val]?).getD false=Steer.base (15+↑a.val) := by decide +kernel
  rw [t ⟨(i-15).toNat,by omega⟩]
  congr 1;dsimp;omega

theorem expose (h : Size v.length m r) (i : Nat) (l : i<(front v).length) :
    install m r v (23+↑i)=((front v)[i]?).getD false := by
  rw [install,if_neg (by omega),show (23:Int)+↑i-15=↑(8+i:Nat) by omega,
    literal _ _ _ h,List.getElem?_append_right (show lead.length≤8+i by change 8≤_;omega),
    show 8+i-lead.length=i by change 8+i-8=i;omega,
    List.getElem?_append_left (by rw [input,List.length_append];omega),input,
    List.getElem?_append_left l]

def mount : Crank.Mount U (input m r v) where
  x := install m r v
  d := 15
  n := 0
  lower := fun i l => if_pos (by omega)
  upper := fun i l => if_neg (by omega)


theorem setup (h : Size v.length m r) : Rally.At (install m r v) 23 (retries v) :=
  ⟨by decide,by decide,west m r v h,expose m r v h⟩

end Rule30.TrackChime.FanIn
