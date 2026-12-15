import Rule30.DoubleTapeRemote

/-! A leftward marker crosses a fixed test location after 820m ticks.
The one near approach 101 ticks before arrival uses 45 known cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


variable {x : Row} {m t a : Nat} {b j : Int}

theorem west_match (h : Lane .left x 0 0) (m : Nat) :
    Seen (run x (820*m)) (-120*m) := by
  have s := (h.left (20*m)).1
  rw [show 41*(20*m)=820*m by omega] at s
  intro i
  have g := get (t₀:= -60+i.val) s (by omega)
  rw [frame,show 0-47*↑(20*m:Nat)+(-60+↑i.val)+↑(820*m:Nat)= -120*↑m-60+↑i.val by omega] at g
  exact g

theorem west_low (h : Lane .left x 0 0)
    (l : t<820*m) (j : Int) (u : j≤ -120*m-49) : run x t j=bit (95+j+10*t) := by
  have r := (h.left (t/41+1)).2 t (by omega) (j-t) (by omega)
  rw [frame,Int.sub_add_cancel,stock] at r
  exact r.trans (bit.same (by omega))

private theorem local_low (h : Lane .left x a b) :
    frame x 22 (b-37)=false := by
  let z := Seal.image 37 8493998722838
  have c (i : Fin 45) : crest (-37+i.val)=z (-37+i.val) :=
    by unfold z;decide +revert +kernel
  have v : frame (shift x b) 22 (-37)=frame z 22 (-37) := by
    apply light_cone
    intro k lo hi
    have d := c ⟨(k+37).toNat,by omega⟩
    dsimp only at d
    rw [show (-37:Int)+↑(k+37).toNat=k by omega] at d
    rw [shift,Int.add_comm,get h (by omega),d]
  rw [move,shift,show (-37:Int)+b=b-37 by omega] at v
  rw [v]
  have e := (Seal.image.filled 37 8493998722838).after 22 0
  exact e.trans (by decide +kernel)

theorem west_absent (h : Lane .left x 0 0) (l : t<820*m) :
    ¬Seen (run x t) (-120*m) := by
  intro f
  have e := f.sync (v:=10*t) (west_low h l)
  have e₀ : (820*(m:Int)-t)%101=0 := by
    rw [show 820*(m:Int)-t=10*(-120*m+10*t)+101*(20*m-t) by omega,
      Int.add_mul_emod_self_left,Int.mul_emod,e]
    decide
  have d := f.high
  rw [←Int.sub_add_cancel (-120*↑m+3) (↑t)] at d
  change frame x t (-120*↑m+3-t)=true at d
  by_cases k : t+101=820*m
  · have a := (h.left (20*m-3)).1
    have b := local_low a
    rw [←Ruler.add,show 41*(20*m-3)+22=t by omega,
      show (0:Int)-47*↑(20*m-3:Nat)-37= -120*↑m+3-t by omega,d] at b
    contradiction
  by_cases k' : t+202=820*m
  · have a := (h.left (20*m-5)).1
    have b := a.early
    have w : frame x t (-120*↑m+3-t)=stock t (-120*↑m+3-t) := by
      have v := phase (41*(20*m-5)) 3
      rw [show t=41*(20*m-5)+3 by omega,Ruler.add,←v]
      apply light_cone
      intro j lo hi
      simpa using b j (by omega)
    rw [w,stock,bit.same (j:=98) (by omega)] at d
    exact absurd d (by decide)
  have gap : t+303=820*m ∨ t+404≤820*m := by omega
  have a := (h.left (t/41+1)).2 t (by omega) (-120*↑m+3-t) (by omega)
  rw [a,stock,bit.same (j:=98) (by omega)] at d
  exact absurd d (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
