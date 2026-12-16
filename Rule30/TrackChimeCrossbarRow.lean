import Rule30.TrackChimeCrossbarLive

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! Both pins occupy individual literal cells. The full
table header comes after the variable-length word. -/

open Steer.Motor (Ready seed prepared)
open Watched (pack pack_bit)
open Spindle (trailer)

def J (r : Nat) := 137*(r+1)
def d (r : Nat) := J r-20
def lead : Word := [true,false,false,true] ++ rail
def tile := lead ++ marker
def rest (m : Nat) := Z 1022 ++ Z (1024*(L m-1)) ++ trailer
def memory (m : Nat) (a b : Bool) := patch a b ++ rest m
def east (m : Nat) (a b : Bool) := TrackUniform.row P (input m a b)
def install (m r : Nat) (a b : Bool) := Steer.Motor.seed (J r) (pack (memory m a b))

variable (m r : Nat) (a b : Bool)

theorem ready : Ready (install m r a b) (J r) (pack (memory m a b)) := prepared _ _

theorem modulus : J r%137=0 ∧ 137≤J r ∧ d r+20=J r := by unfold d J;omega

theorem pad : TrackUniform.pad (input m a b)=1 := by
  rw [TrackUniform.pad,width]
  have := remainder m
  omega

theorem header : (TrackOrigin.literal (Latch.table P)).data
    (TrackUniform.pack (input m a b))=tile ++ memory m a b := by
  rw [TrackUniform.layout,TrackUniform.pack,pad]
  simp only [tile,lead,input,chunk,face,memory,rest,trailer,
    show List.replicate 1 false=[false] from rfl,List.append_assoc,
    List.cons_append,List.nil_append]

theorem literal (i : Nat) :
    east m a b i=((tile ++ memory m a b)[i]?).getD false := by
  rw [east,TrackUniform.row,Encoding.row,←header]
  simp only [show (TrackOrigin.literal (Latch.table P)).start _=0 by rfl,
    if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i by rfl]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact (show ∀k,(TrackOrigin.literal (Latch.table P)).right.read k=false from fun k =>
    by simp [TrackOrigin.literal,Watched.code,Period.read]) _

theorem lower (i : Int) (l : i<↑(J r)) :
    install m r a b i=Steer.base i := by
  have := modulus r
  rw [(ready m r a b).head.rail _ l,Steer.wall,Steer.base,Steer.base]
  congr 2;omega

theorem upper (i : Int) (l : ↑(d r)≤i) :
    install m r a b i=east m a b (i-↑(d r)) := by
  let k := (i-↑(d r)).toNat
  have h : i-↑(d r)=↑k := by unfold k;omega
  have := modulus r
  rw [h,literal]
  by_cases u : k<50
  · rw [List.getElem?_append_left (show k<tile.length from u)]
    by_cases v : k<20
    · rw [lower _ _ _ _ _ (by omega),tile,
        List.getElem?_append_left (show k<lead.length from v)]
      have e : ∀q : Fin 20,Steer.base (↑q.val-20)=(lead[q.val]?).getD false :=
        by decide +kernel
      rw [←e ⟨k,v⟩,Steer.base,Steer.base];congr 2;dsimp;omega
    rw [tile,List.getElem?_append_right (show lead.length≤k from Nat.le_of_not_lt v),
      show lead.length=20 by rfl,marker,Steer.Motor.header,
      List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),List.getElem_ofFn]
    exact (show install m r a b i=Steer.Motor.cruise.testBit (k-20) by
      have e := (ready m r a b).head.word (k-20) (by omega)
      rw [show (↑(J r):Int)+↑(k-20:Nat)=i by omega] at e
      exact e.symm)
  rw [List.getElem?_append_right (show tile.length≤k from Nat.le_of_not_lt u),
    show tile.length=50 by rfl,←pack_bit]
  have e := (ready m r a b).data (k-50)
  rwa [show (↑(J r):Int)+30+↑(k-50:Nat)=i by omega] at e

def mount : Crank.Mount P (input m a b) where
  x := install m r a b
  d := d r
  n := 0
  lower := fun j l => lower m r a b j (by omega)
  upper := upper m r a b

end Rule30.TrackChime.Crossbar
