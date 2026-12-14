import Rule30.CompassOscillate

/-!
The changing bit is an actual Rule 30 cell. It reaches the two
boundary histories only after the arrival of its signal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases
open Ruler
open Center.Reverse renaming word → grab
open Port.Wake.Write (sameCone)

variable {x : Row} {b : Int} {t j i : Nat}

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem pins (z : Fin 32) (u : Fin 5) (r : Fin 2) :
    (evolve (header z.val) u.val).testBit (8+r.val)=
      (if r.val=0 then 21 else 11 : Nat).testBit u.val := by decide +revert

private theorem readout (z : Fin 32) :
    (evolve (header z.val) 4).testBit 10=(0xb8:Nat).testBit (z.val%2^3) := by
  decide +revert +kernel

theorem history (h : Lane .right x t b) (lt : j<5) (lo : i<2) :
    frame x j (b-1+i)=(if i=0 then 21 else 11 : Nat).testBit j := by
  have a : Fits x (b-9) 14 9043 := (Leg.entry (l:=.stayRight) h).1
  rw [show b-1+i=b-9+↑(8+i:Nat) by omega,sameCone (inputs a 5) (by omega)]
  exact pins ⟨_,Center.Reverse.short _ _ 5⟩ ⟨_,lt⟩ ⟨_,lo⟩

theorem raw (h : Lane .right x t b) :
    frame x 4 (b+1)=color x b := by
  have a : Fits x (b-9) 14 9043 := (Leg.entry (l:=.stayRight) h).1
  rw [show b+1=b-9+↑(10:Nat) by omega,sameCone (inputs a 5) (by decide),
    readout ⟨_,Center.Reverse.short _ _ 5⟩,cut _ _ (by decide),color,show b-9+14=b+5 by omega]

theorem raw_step (h : Lane .right x t b) :
    frame x 4 (b-1)=true ∧ frame x 4 b=false ∧ frame x 4 (b+1)=color x b ∧
    frame x 5 (b-1)=(!color x b) := by
  have u := history (i:=0) (j:=4) h (by decide) (by decide)
  have v := history (i:=1) (j:=4) h (by decide) (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [Int.natCast_one,Int.sub_add_cancel] at v
  change frame x 4 (b-1)=true at u
  change frame x 4 b=false at v
  refine ⟨u,v,raw h,?_⟩
  rw [show 5=4+1 by decide,add,tick,u,Int.sub_add_cancel,v,show b-1+2=b+1 by omega,raw h]
  cases color x b <;> decide

theorem color_at (a : Lane .right x t b) (k : Nat) :
    run x (10*k+4) (b+k+5)=read x b k ∧
    run x (10*k+5) (b+k+4)=(!read x b k) := by
  obtain ⟨_,_,u,v⟩ := raw_step (Lane.right a k).1
  rw [←add,frame,show b-9*↑k+1+↑(10*k+4:Nat)=b+k+5 by omega] at u
  rw [←add,frame,show b-9*↑k-1+↑(10*k+5:Nat)=b+k+4 by omega] at v
  exact ⟨u,v⟩

theorem actual (a : Lane .right x t b) (m : Nat) (z : Bool) :
    ∃ k, m≤k ∧ k≤m+10 ∧ run x (10*k+4) (b+k+5)=z ∧
      run x (10*k+5) (b+k+4)=(!z) := by
  obtain ⟨i,le,e⟩ := both a m z
  have h := color_at a (m+i)
  rw [e] at h
  exact ⟨m+i,by omega,by omega,h⟩

end Rule30.Rotor.Front.Pair.Compass.Cases
