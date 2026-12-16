import Rule30.TrackChimeFuseResult

namespace Rule30.TrackChime.Fuse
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
open Rally (sel spread)
open FanIn (pop Spike)

/-! The literal input starts at 77. Both backgrounds, the
program and the entire ending are fixed for each vector length. -/

def lead : Word := [true,false,false,true]
def trailer := Rotor.Front.Pair.Compass.Queue.data (Latch.table P) ++ [true]
def east (v : Word) (r : Nat) := TrackUniform.row P (input v r)
def install (v : Word) (r : Nat) : Row := fun i =>
  if i<73 then Steer.base i else east v r (i-73)

variable (v : Word) (r : Nat)

theorem header (h : fits v.length r) :
    (TrackOrigin.literal (Latch.table P)).data (TrackUniform.pack (input v r))=
      lead ++ (input v r ++ trailer) := by
  rw [TrackUniform.layout,TrackUniform.pack,pad _ _ h]
  simp only [lead,trailer,show List.replicate 1 false=[false] by rfl,
    List.append_assoc,List.cons_append,List.nil_append]

theorem literal (h : fits v.length r) (i : Nat) :
    east v r i=((lead ++ (input v r ++ trailer))[i]?).getD false := by
  rw [east,TrackUniform.row,Encoding.row,←header _ _ h]
  simp only [show (TrackOrigin.literal (Latch.table P)).start _=0 by rfl,
    if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i by rfl]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact (show ∀k,(TrackOrigin.literal (Latch.table P)).right.read k=false from fun k =>
    by simp [TrackOrigin.literal,Watched.code,Period.read]) _

theorem west (h : fits v.length r) (i : Int) (l : i<77) :
    install v r i=Steer.base i := by
  rw [install]
  split
  · rfl
  rw [show i-73=↑(i-73).toNat by omega,literal _ _ h,
    List.getElem?_append_left (show (i-73).toNat<lead.length by change _<4;omega)]
  have t : ∀a : Fin 4,(lead[a.val]?).getD false=Steer.base (73+↑a.val) := by decide +kernel
  rw [t ⟨(i-73).toNat,by omega⟩]
  congr 1;dsimp;omega

theorem expose (h : fits v.length r) (i : Nat) (l : i<(blocks v).length) :
    install v r (77+↑i)=((blocks v)[i]?).getD false := by
  rw [install,if_neg (by omega),show (77:Int)+↑i-73=↑(4+i:Nat) by omega,
    literal _ _ h,List.getElem?_append_right (show lead.length≤4+i by change 4≤_;omega),
    show 4+i-lead.length=i by change 4+i-4=i;omega,
    List.getElem?_append_left (by rw [input,List.length_append];omega),input,
    List.getElem?_append_left l]

def mount : Crank.Mount P (input v r) where
  x := install v r
  d := 73
  n := 0
  lower := fun i l => if_pos (by omega)
  upper := fun i l => if_neg (by omega)

end Rule30.TrackChime.Fuse
