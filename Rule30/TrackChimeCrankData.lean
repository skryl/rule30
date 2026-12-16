import Rule30.TrackChimeCrankAlarm

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! The unmodified program and blank right tail fit against the
steering medium. The inverse command is wholly inside the literal input. -/

open Spindle (P front trailer)

def east (m : Nat) (b : Bool) := TrackUniform.row P (word m b)

theorem size (m : Nat) (b : Bool) : (word m b).length=S m*17 :=
  List.length_ofFn

theorem digit (m : Nat) (b : Bool) (j : Nat) (l : j<S m*17) :
    (word m b)[j]?=some (install m b (2172+↑j)) := by
  rw [word,List.getElem?_ofFn,dif_pos l]

theorem pad (m : Nat) (b : Bool) : TrackUniform.pad (word m b)=2 := by
  rw [TrackUniform.pad,size]
  have := residues m
  omega

theorem header (m : Nat) (b : Bool) :
    (TrackOrigin.literal (Latch.table P)).data (TrackUniform.pack (word m b)) =
    front ++(word m b ++ trailer) := by
  rw [TrackUniform.layout,TrackUniform.pack,pad]
  simp only [front,trailer,show List.replicate 2 false=[false,false] from rfl,
    List.append_assoc,List.cons_append,List.nil_append]

theorem literalBit (m : Nat) (b : Bool) (i : Nat) :
    east m b i=((front ++ (word m b ++ trailer))[i]?).getD false := by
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

theorem free (m : Nat) (b : Bool) (i : Int) (l : 2167≤i) :
    install m b i=east m b (i-2167) := by
  by_cases a : i<2172
  · rw [show i-2167=↑(i-2167).toNat by omega,literalBit,
      List.getElem?_append_left (by change _<5;omega),
      below _ _ _ (by have := bounds m;omega)]
    have v : ∀j : Fin 5,Steer.base (2167+↑j.val)=(front[j.val]?).getD false :=
      by decide +kernel
    rw [←v ⟨(i-2167).toNat,by omega⟩]
    congr 1;dsimp;omega
  let q := (i-2172).toNat
  rw [show i-2167=↑(5+q:Nat) by unfold q;omega,literalBit,
    List.getElem?_append_right (show front.length≤5+q by change 5≤_;omega),
    show 5+q-front.length=q by change 5+q-5=q;omega]
  by_cases t : q<S m*17
  · rw [List.getElem?_append_left (by rw [size];exact t),digit _ _ _ t]
    change _=install m b (2172+↑q)
    congr 1
    unfold q;omega
  have r : gate m≤i := by unfold gate;unfold q at t;omega
  have z : (pin m:Int)<i := by unfold gate at r;unfold pin;have := large m;omega
  rw [List.getElem?_append_right (by rw [size];omega),size,above _ _ _ z,
    base,if_neg (by omega),show (i-↑(gate m)).toNat=q-S m*17 by unfold q gate;omega]

end Rule30.TrackChime.Crank
