import Rule30.HiddenTileElmTiming

/-! A common stock phase just before arrivals from either direction.
At arrival the first bit falls. Its neighbor identifies the direction. -/
namespace Rule30.HiddenTile.Yew
open Rotor.Front.Pair
open Rotor.Front
open Rotor.Front.Pair.Compass (Lane Leg bit)
open Ruler (frame)

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

dispatchCutCertificate corner 4521 888205 0 1 0 13 10 80 11 0 1 0 60 16

variable {x : Row} {a : Int} {t : Nat}

def Clasp (x : Row) (a : Int) (b : Bool) (t d : Nat) : Prop :=
  (∀u<d,∀i : Fin 2,frame x u (a+↑i.val)=Compass.stock (t+u) (a+↑i.val)) ∧
  frame x d a=false ∧ frame x d (a+1)=(!b) ∧ frame x d (a+2)=true

theorem left (g : Lane .left x t a) : Clasp x (a-31) true t 31 := by
  have y := g.1
  change (95+a+11*↑t)%101=95 at y
  constructor
  · intro u l i
    have z := Elm.Slab.exposed g u (16+i.val) (by omega)
    rw [show a-47+↑(16+i.val:Nat)=a-31+↑i.val by omega] at z
    rw [z,Compass.stock,bit.same (j:=64+↑i.val+11*↑u) (by omega)]
    exact (by decide +kernel : ∀v : Fin 31,∀i : Fin 2,
      (evolve 12276929368457721174388 v.val).testBit (16+i.val)=
        bit (64+↑i.val+11*↑v.val)) ⟨u,l⟩ i
  have r := Elm.Slab.exposed g 31 16 (by omega)
  have s := Elm.Slab.exposed g 31 17 (by omega)
  have v := Elm.Slab.exposed g 31 18 (by omega)
  rw [show a-47+↑(16:Nat)=a-31 by omega] at r
  rw [show a-47+↑(17:Nat)=a-31+1 by omega] at s
  rw [show a-47+↑(18:Nat)=a-31+2 by omega] at v
  rw [r,s,v]
  decide +kernel

theorem right (g : Lane .right x t a) : Clasp x (a-8) false t 11 := by
  have y := g.1
  change (95+a+11*↑t)%101=90 at y
  have e := Leg.entry (l:=.stayRight) g
  have v : Mark corner_q0 13 corner_word x (a-8) := by
    refine ⟨?_,⟨0,by decide,fun _ q => False.elim (Nat.not_lt_zero _ q)⟩⟩
    intro i l
    have z := e.1 (i+1) (by change _<14;omega)
    rw [show a-↑Leg.stayRight.width+↑(i+1:Nat)=a-8+↑i by
      change a-↑(9:Nat)+_=_
      omega] at z
    exact z.trans ((by decide +kernel : ∀j : Fin 13,
      Leg.stayRight.seed.testBit (j.val+1)=corner_word.testBit j.val) ⟨i,l⟩)
  have b := (g.right 1).1.2.1.1
  change Fits (frame x 10) (a-9) 5 17 at b
  constructor
  · intro u l i
    by_cases h : u<10
    · rw [(corner _ _ v).2 _ h _ i.isLt,Nat.testBit_shiftRight,Compass.stock,
        bit.same (j:=82+↑i.val+11*↑u) (by omega)]
      exact (by decide +kernel : ∀z : Fin 10,∀i : Fin 2,
        corner_drive.testBit (2*z.val+i.val)=bit (82+↑i.val+11*↑z.val)) ⟨u,h⟩ i
    rw [show u=10 by omega,show a-8+↑i.val=a-9+↑(1+i.val:Nat) by omega,
      b _ (by omega),Compass.stock,bit.same (j:=91+↑i.val) (by omega)]
    exact (by decide +kernel : ∀j : Fin 2,(17:Nat).testBit (1+j.val)=bit (91+↑j.val)) i
  have r := b 1 (by decide)
  have s := b 2 (by decide)
  have d := b 3 (by decide)
  have h := b 4 (by decide)
  rw [show a-9+↑(1:Nat)=a-8 by omega] at r
  rw [show a-9+↑(2:Nat)=a-8+1 by omega] at s
  rw [show a-9+↑(3:Nat)=a-8+2 by omega] at d
  rw [show a-9+↑(4:Nat)=a-8+3 by omega] at h
  rw [show 11=10+1 by decide,Ruler.add,Rotor.tick,Rotor.tick,Rotor.tick,
    show a-8+1+1=a-8+2 by omega,show a-8+1+2=a-8+3 by omega,show a-8+2+1=a-8+3 by omega,
    r,s,d,h]
  rw [show (17:Nat).testBit 4=true by decide,Bool.true_or]
  decide

end Rule30.HiddenTile.Yew
