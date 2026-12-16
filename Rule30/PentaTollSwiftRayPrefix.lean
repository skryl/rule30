import Rule30.PentaTollEyeCausal

/-! Two cuts of the existing Eye certificate, eleven and twelve
ticks before reception. Both cuts concern ordinary unedited rows. -/
namespace Rule30.Penta.Toll.Swift.Ray
open Rule30.HiddenTile
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem prefix0 {x : Row} (h : Eye.Set x false) :
    Has (Ruler.frame x 76) 279 13 0xa82 := by
  have t : Eye.test 292 (evolve (Eye.jam false) 31) 31
      (312+Holly.Home.size (Eye.delay false)) (Eye.jam false) 4294967295 (Eye.first false)=true := by
    decide +kernel
  have g := (Eye.reach (Holly.Home.Nine.Edge.begin h.waited) t).1
  rw [←Ruler.add,show Holly.Home.wait (Eye.delay false)+31=76 by decide] at g
  have b : ∀i : Fin 13,(0xa82:Nat).testBit i.val=
      (evolve (Eye.jam false) 31).testBit (279+i.val) := by decide +kernel
  intro i l
  have v := b ⟨i,l⟩
  dsimp only at v
  rw [v,g _ (by omega)]
  congr 1;omega

theorem prefix1 {x : Row} (h : Eye.Set x true) :
    Has (Ruler.frame x 75) 279 22 0x1a487d := by
  have t : Eye.test 301 (evolve (Eye.jam true) 21) 21
      (312+Holly.Home.size (Eye.delay true)) (Eye.jam true) 4294967295 (Eye.first true)=true := by
    decide +kernel
  have g := (Eye.reach (Holly.Home.Nine.Edge.begin h.waited) t).1
  rw [←Ruler.add,show Holly.Home.wait (Eye.delay true)+21=75 by decide] at g
  have b : ∀i : Fin 22,(0x1a487d:Nat).testBit i.val=
      (evolve (Eye.jam true) 21).testBit (279+i.val) := by decide +kernel
  intro i l
  have v := b ⟨i,l⟩
  dsimp only at v
  rw [v,g _ (by omega)]
  congr 1;omega

theorem align (x : Row) (t : Nat) :
    Ruler.frame (Eye.sample (Holly.Home.start (drift x 10270 (-4740)))) t=
      drift x (69106+t) (-146+t) := by
  rw [Eye.portFrame,Eye.sample,Eye.portFrame,Eye.displace]
  change drift (drift (drift (drift x 10270 (-4740)) 965 (-790)) _ _) _ _=_
  rw [more,more,more]
  simp only [←Nat.add_assoc,←Int.add_assoc]
  rfl

def Framed (x : Row) (q : Bool) :=
  Eye.Set (Eye.sample (Holly.Home.start (drift x 10270 (-4740)))) q

variable {x : Row}

theorem ready0 (e : Framed x false) :
    Has (run x 69182) 209 13 0xa82 := by
  have b := prefix0 e
  rw [align,drift,show 69106+76=69182 by decide] at b
  intro i l
  have z := b i l
  rwa [Fir.view,show (-146:Int)+↑(76:Nat)+(279+↑i)=209+↑i by omega] at z

theorem ready1 (e : Framed x true) :
    Has (run x 69181) 208 22 0x1a487d := by
  have b := prefix1 e
  rw [align,drift,show 69106+75=69181 by decide] at b
  intro i l
  have z := b i l
  rwa [Fir.view,show (-146:Int)+↑(75:Nat)+(279+↑i)=208+↑i by omega] at z

end Rule30.Penta.Toll.Swift.Ray
