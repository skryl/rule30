import Rule30.TrackDuetMonitor

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)

open HiddenTile hiding Ready
open HiddenTile.Holly HiddenTile.Holly.Home.Nine
open Birch (Exterior)
open ForwardLoom.B75.Meter (stock)

def edge (n : Nat) := 12+2*n

def tape (x : Row) (n : Nat) : Word :=
  List.ofFn fun i : Fin n => x (↑(edge i.val)+1)

def Loaded (x : Row) (u : Word) :=
  Ready x (slot 0) ∧ Tail x (edge u.length) ∧ tape x u.length=u ∧
    TrackNeedle.First (fun i => x (↑(edge i))=true) 0 u.length

def Fixed (e : Encoding) := ∀u,Loaded (e.row u) u

def pad (u : Word) (k : Nat) :=
  if k=2*u.length then true else if k%2=0 then false else (u[k/2]?).getD false

def load (a d : Nat) (l : 0<d) : Encoding where
  left := (install a d l).left
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data u := List.ofFn fun i : Fin (a+edge u.length+1) =>
    if i.val<a then stock (-↑a+↑i.val)
    else if i.val<a+12 then (data (phase 0)).testBit (i.val-a)
    else pad u (i.val-(a+12))

variable {a d : Nat} (l : 0<d) (e : Exterior stock a d)

include e in
theorem installed (u : Word) : Ready ((load a d l).row u) (slot 0) := by
  constructor
  · intro i hi
    rw [Encoding.row]
    simp only [load,ForwardLoom.B75.Meter.install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,edge]
    split
    · rename_i g
      simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  intro i hi
  have w : width (phase (slot 0))≤11 := by decide
  rw [Encoding.row]
  simp only [load,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,edge]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),if_pos (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]
  rfl

theorem clean (a : Nat) (u : Word) : Tail ((load a d l).row u) (edge u.length) := by
  intro i w
  rw [Encoding.row]
  simp only [load,List.length_ofFn]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp [Period.read]

theorem copy (a : Nat) (u : Word) (k : Nat) (w : k≤2*u.length) :
    (load a d l).row u (12+↑k)=pad u k := by
  rw [Encoding.row]
  simp only [load,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,edge]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),if_neg (by omega),
    show ((12:Int)+↑k- -↑a).toNat-(a+12)=k by omega]

include e in
theorem loaded : Fixed (load a d l) := by
  intro u
  refine ⟨installed l e _,clean l a _,?_,Nat.zero_le _,?_,?_⟩
  · apply List.ext_getElem
    · simp [tape]
    intro i _ hi
    simp only [tape,List.getElem_ofFn]
    rw [show (↑(edge i):Int)+1=12+↑(2*i+1:Nat) by unfold edge;omega,
      copy l a u _ (by omega),pad,if_neg (by omega),if_neg (by omega),
      show (2*i+1)/2=i by omega,List.getElem?_eq_getElem hi];rfl
  · dsimp only
    rw [show (↑(edge u.length):Int)=12+↑(2*u.length:Nat) by unfold edge;omega,
      copy l a u _ (by omega),pad,if_pos rfl]
  intro i _ hi
  dsimp only
  rw [show (↑(edge i):Int)=12+↑(2*i:Nat) by unfold edge;omega,
    copy l a u _ (by omega),pad,if_neg (by omega),if_pos (by omega)]
  decide

theorem fixed : ∃e : Encoding,Fixed e := by
  obtain ⟨a,d,l,e⟩ := exterior
  exact ⟨_,loaded l e⟩

end Rule30.TrackDuet
