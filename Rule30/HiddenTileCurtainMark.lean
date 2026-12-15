import Rule30.HiddenTileRestartCode

/-!
A wider strict alarm. The 13-site seam has 158 more cold sites
on its west when it reports. For the next 77 ticks a known part
of the eastern suffix rules out a second copy of the whole alarm.
-/
namespace Rule30.HiddenTile.Curtain
open Ruler (frame)
set_option maxRecDepth 5000

def mark : Nat := 0x2b51ca53f47294fd1ca53f47294fd1ca53f47294fd1

def detector : Detector where
  start := -170
  pattern := List.ofFn fun i : Fin 171 => mark.testBit i.val
  nonempty := by intro h;have e := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at e;omega

theorem fires (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ Strip (frame x t) (-170-↑t) 171 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    rw [frame,show (-170:Int)-↑t+↑i+↑t= -170+↑i by omega]
    exact h ⟨i,by rw [List.length_ofFn];omega⟩
  intro h i
  have l : i.val<171 := i.isLt
  have g := h i.val l
  rw [frame,show (-170:Int)-↑t+↑i.val+↑t= -170+↑i.val by omega] at g
  exact g

theorem narrow {x : Row} {t : Nat} (h : detector.fires (run x t)) :
    Strip (frame x t) (-12-↑t) 13 Pace.mark := by
  have a := (fires _ _).mp h
  have b : ∀ i : Fin 13, mark.testBit (158+i.val)=Pace.mark.testBit i.val := by decide +kernel
  intro i hi
  rw [show (-12:Int)-↑t+↑i= -170-↑t+↑(158+i) by omega,a _ (by omega)]
  exact b ⟨i,hi⟩

set_option maxHeartbeats 8000000 in
theorem offsets : ∀ d : Fin 78, 0<d.val →
    ¬∀ i : Fin 93, d.val+i.val<93 →
      (Pace.roll mark d.val).testBit (78-d.val+i.val)=mark.testBit (78+i.val) := by
  decide +kernel

theorem noRepeat {x y : Row} {t d : Nat} (lo : 0<d) (hi : d<78)
    (a : detector.fires (run x t)) (b : detector.fires (run y (t+d)))
    (same : ∀ i, -92≤i → i≤0 → run x (t+d) i=run y (t+d) i) : False := by
  apply offsets ⟨d,hi⟩ lo
  intro i l
  dsimp only at l ⊢
  have e := Difference.history ((fires _ _).mp a) d (78-d+i.val) (by omega)
  rw [←Ruler.add,frame,show (-170:Int)-↑t+↑(78-d+i.val)+↑(t+d)= -92+↑i.val by omega,
    same _ (by omega) (by omega)] at e
  have f := (fires _ _).mp b (78+i.val) (by omega)
  rw [frame,show (-170:Int)-↑(t+d)+↑(78+i.val)+↑(t+d)= -92+↑i.val by omega] at f
  exact e.symm.trans f

end Rule30.HiddenTile.Curtain
