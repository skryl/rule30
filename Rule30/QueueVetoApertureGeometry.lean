import Rule30.QueueVetoApertureCone

/-! The 13,722 ticks of a real slot before the aperture.
A free continuation is allowed beyond the finite cone. -/
namespace Rule30.QueueVeto.Aperture
open TagRelay TagRelay.Apex
open TrackChime
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Fir (view)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {x y : Row} {b : Bool}

def Prepared (x : Row) (b : Bool) := Has x 29 13978 (seed b)

theorem enter (g : Ready x (load y) 5) (u : Prepared x b) :
    Has (start x) 0 13990 (moving b) := by
  have p : Has x (-27) 27 key := by
    intro k h
    rw [g.base _ (by omega),load,feed,if_neg (by omega)]
    congr 1;omega
  have w : Has x 0 29 (code 5) := g.word
  have a : Has x (-27) 14034 (packet b) := p.append (w.append u)
  have z : Has (run x 22) (-5) 13990 (evolve (packet b) 22) := a.after 22 (by decide)
  have r : Has (view (run x 22) (-5)) 0 13990 (evolve (packet b) 22) := by
    intro i l
    rw [view,Int.zero_add]
    exact z i l
  have e := TagRelay.Apex.stage (y:=Holly.Home.cold y) g
  have v := Holly.Home.zeros e.base
  have j := (v.append r).after (m:=13990) 640 (by decide)
  rw [Fir.view_run,←run_add] at j
  intro i l
  rw [moving,j i l,start,view,view]
  congr 1;omega

theorem western (g : Ready x (Octet.issue y) 5) :
    Has (start x) (-12149) 12149 wave := by
  have p := routed (r:=Octet.plate) (n:=1157) (y:=y) g (by decide)
  have r : ∀ k : Fin 101,base.testBit k.val=
      Rotor.Front.Pair.Compass.stock 90 (-12149+(k.val:Int)) := by decide +kernel
  have u : Has (start x) (-12149) 12085 (Center.Masks.repeatBlock 101 base 7) := by
    intro i l
    rw [p.2.1 _ (by change (-12149:Int)-2≤_;omega) (by omega),west,if_pos (by omega)]
    rw [Center.Masks.repeat_bit,decide_eq_true (by omega),Bool.true_and,r ⟨i%101,by omega⟩]
    unfold Rotor.Front.Pair.Compass.stock Rotor.Front.Pair.Compass.bit
    dsimp only
    rw [show (↑(i%101:Nat):Int)=(i:Int)%101 by omega, ←Int.add_assoc,
      ←Int.add_assoc (95:Int) (-12149) (i:Int), Int.add_emod _ ((11:Int)*↑(90:Nat)),
      Int.add_emod_emod, Int.add_emod_emod, Int.emod_add_emod]
  have v : Has (start x) (-64) 64 TagRelay.Apex.patch := by
    intro i l
    rw [p.2.1 _ (by change (-12149:Int)-2≤_;omega) (by omega),west,if_neg (by omega),
      show (-64+(i:Int)+64).toNat=i by omega]
  exact u.append v

theorem propagate (g : Ready x (Octet.issue y) 5) (u : Prepared x b) :
    Has (run x 13722) 266 19 (prefixBits b) := by
  have m := enter (y:=Octet.plate.arm plan west 1157 y) g u
  have w := western g
  have z := ((w.append m).after (m:=19) 13060 (by decide)).replace (Nat.le_refl _) (certified b)
  rw [start,Fir.view_run,←run_add] at z
  intro i l
  rw [z i l,view]
  congr 1;omega

theorem present (g : Ready x (Octet.issue y) 5) (u : Prepared x b) :
    Input (run x 13722) b :=
  (Has.split (n:=11) (m:=8) (a:=1130) (b:=guard b) (propagate g u)).2

end Rule30.QueueVeto.Aperture
