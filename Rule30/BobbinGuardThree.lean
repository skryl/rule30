import Rule30.BobbinGuardLimit
import Rule30.ForwardLoomBobbinPop

/-! Three genuine phase-three writes in the virtual computation
attain the bound. Its duration in source commands is unbounded. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (body age elapsed)
open Fifo.Lace (Pairs same)
open Fifo.Lace.Return (input board)
set_option Elab.async false
set_option maxRecDepth 12000

def three (N : Nat) := zeros (5*N)++
  [false,false,false,true,false,false,false,false,true,false,false,false,false,true]

variable {u : Pairs} {j k N : Nat}

theorem highEnd (N : Nat) :
    (three N).length=5*N+14 ∧ ∃ x,three N=x++[true] := by
  refine ⟨?_,zeros (5*N)++[false,false,false,true,false,false,false,false,true,
    false,false,false,false],by rw [List.append_assoc];rfl⟩
  simp [three,zeros,copies.length]

theorem highs (N : Nat) : (Fifo.read (three N) 0).ones=[3,3,3] := by
  change (Fifo.scan (Fifo.phase 0) (three N)).ones=_
  rw [three,Fifo.skip,show Fifo.phase (0+5*N)=0 by apply Fin.ext;change (0+5*N)%5=0;omega]
  rfl

theorem finish (N : Nat) :
    Queue.Flare.Focus.Path.live source (three N) ((three N).length+3) ∧
      line source (three N) ((three N).length+3)=[] := by
  constructor
  · intro i l e
    have h := Fifo.BoardTail.twoWaves (w:=three N) (Nat.zero_le i) e
    rw [highs] at h
    have z : ∀ q : Fifo.Digit,Fifo.BoardTail.work q [3,3,3]=3 := by decide
    rw [z] at h
    change 0+(three N).length+3≤i at h
    omega
  have e := Fifo.produced (three N) 0
  rw [Nat.zero_add,highs] at e
  have h : line source (three N) (three N).length=[false,false,false] := e
  rw [HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,h]
  rfl

theorem below (h : Window u j) :
    age j (line source (input u) j)<2^(j+Width u j)*3 := by
  obtain ⟨xs,e⟩ := h.2.2.2
  have g := tailWeight (xs:=xs) h.2.1 e
  have := Nat.two_pow_pos (Width u j)
  rw [age,Nat.pow_add,Nat.mul_assoc]
  change 16*(body _+2)≤17*2^Width u j at g
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem above (k N : Nat) : 2^(k+(three N).length)*3≤age k (three N) := by
  obtain ⟨x,e⟩ := (highEnd N).2
  rw [e,List.length_append,show [true].length=1 from rfl,age,Queue.Binary.appended,
    show body [true]=2 from rfl,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  have := (Queue.Binary.bounds x).1
  exact Nat.mul_le_mul_left _ (by omega)

theorem triple (g : ¬same u) (h : Window u j) (l : (three N).length≤Width u j) :
    ∃ k n m, Complete u j k n (three N) ((three N).length+3) m := by
  let v := three N
  let k := j+Width u j-v.length
  let n := age k v-(clock u).E
  have r : k+v.length=j+Width u j := by unfold k v;omega
  have a : k%5=0 := by
    have p : (j+Width u j)%5=4 := congrArg Fin.val h.2.1
    have f : v.length=5*N+14 := (highEnd N).1
    omega
  have z := below h
  rw [←r] at z
  have e := Nat.lt_of_lt_of_le z (above k N)
  change age j (line source (input u) j)<age k v at e
  obtain ⟨_,b,d⟩ := Queue.Binary.reaches ((board u).initialAge _) (lives g j)
  change (clock u).E+_=age j (line source (input u) j) at b
  have p : (clock u).E+n=age k v := by unfold n;exact Nat.add_sub_of_le (by omega)
  have q : Located (clock u) (CTS.initial source v) k n := by
    refine ⟨?_,p,Nat.le_trans l (Nat.le_trans d ?_)⟩
    · apply Fin.ext
      simp [CTS.initial,Queue.phase,source,a]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold k v;omega)) _
  obtain ⟨m,w⟩ := (extend (table u) (show Queue.Binary.State (clock u)
    (CTS.initial source v) n from ⟨_,q⟩)).mpr (finish N).1
  have y := (scaled (table u) q).mp w
  have f : (clock u).E+m=age (k+(v.length+3)) (line source v (v.length+3)) := by
    rw [age,Nat.pow_add,Nat.mul_assoc]
    exact y.2
  have endMark : line source v (v.length+3)=[] := (finish N).2
  rw [endMark,←Nat.add_assoc,r,age,body] at f
  have o := (bracket (j+1) (line source (input u) (j+1))).1
  change 2^(j+1+Width u (j+1)+1)<_ at o
  rw [←expansion h,show j+1+(Width u j+4)+1=j+Width u j+3+3 by omega,
    Nat.pow_add 2 (j+Width u j+3),show (2^3:Nat)=8 from rfl] at o
  have t := (Queue.Binary.reaches ((board u).initialAge _) (lives g (j+1))).2.1
  change (clock u).E+elapsed source (input u) (j+1)=age (j+1)
    (line source (input u) (j+1)) at t
  have c := (recorded (table u) (show Queue.Binary.State (clock u)
    (CTS.initial source v) n from ⟨_,q⟩) w).2.2
  exact ⟨k,n,m,⟨by omega,by omega,q.2⟩,a,w,endMark,by omega⟩

end Rule30.ForwardLoom.Bobbin.Guard
