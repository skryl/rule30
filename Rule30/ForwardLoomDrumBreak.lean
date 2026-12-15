import Rule30.ForwardLoomDrumEntry

/-! The physical record count is a distance. After k+1 records the
mark has moved to the position for the remaining records. Its last
visit produces the first mark at the fixed station. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile
open Ruler (frame)

theorem probe0 : Probe 0 11 := Or.inl ⟨rfl,rfl⟩
theorem probe20 : Probe 20 43 := Or.inr ⟨rfl,rfl⟩

def due (b : Bool) (w : List Bool) (m : Nat) := stage b w+1095*m-43

variable {x : Row} {b : Bool} {w : List Bool}

theorem Mounted.record (h : Mounted x (!b) b w) (k : Nat) :
    Strip (run x (due b w (k+1)))
      (306*(↑(loads b w)-↑(k+1))-43) 76 mark := by
  have e := (geometry b w).2.2.1
  have z := (h.fall.travel k).mark
  rw [←Ruler.add,←Ruler.add,show stage b w+(1095*k+1052)=due b w (k+1)
    by unfold due;omega] at z
  intro i hi
  have a := z i hi
  rw [Ruler.frame,
    show gate w.length-1401*↑k-1401+↑i+↑(due b w (k+1)) =
      306*(↑(loads b w)-↑(k+1))-43+↑i by unfold due;omega] at a
  exact a

theorem Mounted.last (h : Mounted x (!b) b w) :
    Strip (run x (cut b w)) (-43) 76 mark := by
  have l : 0<loads b w := by unfold loads;omega
  have e := (geometry b w).2.2.2.1
  have v := h.record (loads b w-1)
  rw [Nat.sub_add_cancel l,show due b w (loads b w)=cut b w by unfold due;omega,
    show 306*((↑(loads b w):Int)-↑(loads b w))-43= -43 by omega] at v
  exact v

theorem Mounted.clean (h : Mounted x (!b) b w) {t d gap : Nat}
    (p : Probe d gap) (u : t+gap<cut b w+43) {i : Int} (l : i≤↑d) :
    run x t i=clock t i := by
  obtain ⟨v,e,_⟩ := (geometry b w).2.2
  by_cases a : t≤stage b w
  · exact h.unchanged (.inr a) (by unfold Probe at p;omega)
  have z := h.fall.clean (m:=loads b w) (t:=t-stage b w) (i:=i-↑t) p (by omega) (by omega)
  rw [←Ruler.add,stock_after,show stage b w+(t-stage b w)=t by omega,
    Ruler.frame,show i-↑t+↑t=i by omega] at z
  exact z

theorem Mounted.loss (h : Mounted x (!b) b w) {t d gap : Nat}
    (p : Probe d gap) (u : t+gap=cut b w+43) :
    run x t (↑d)≠clock t (↑d) := by
  obtain ⟨v,e,_⟩ := (geometry b w).2.2
  have l : 0<loads b w := by unfold loads;omega
  have z := h.fall.loss (m:=loads b w) (t:=t-stage b w) p (by unfold Probe at p; omega)
  rw [←Ruler.add,stock_after,show stage b w+(t-stage b w)=t by unfold Probe at p; omega,
    show gate w.length-306*↑(loads b w)-↑(t-stage b w)+↑d=↑d-↑t
      by unfold Probe at p; omega,Ruler.frame,show (↑d:Int)-↑t+↑t=↑d by omega] at z
  exact z

theorem Mounted.first (h : Mounted x (!b) b w) :
    note.fires (run x (cut b w)) ∧ ∀ t, t<cut b w → ¬ note.fires (run x t) :=
  ⟨marked h.last,fun _ ht => silent (t:=_) fun _ l => h.clean probe20 (by omega) l⟩

theorem Mounted.firstSong (h : Mounted x (!b) b w) :
    song x (cut b w+24) ∧ ∀ t, t<cut b w+24 → ¬ song x t := by
  have := (geometry b w).2.2.2.2
  exact ⟨heard (by omega) (fun _ ht => h.clean probe0 (by omega) (by decide))
    (h.loss probe0 (by omega)),fun _ ht => unheard fun _ l => h.clean probe0 (by omega) (by decide)⟩

theorem Mounted.off (h : Mounted x b b w) :
    (∀ t i, i≤20 → run x t i=clock t i) ∧
    (∀ t, ¬note.fires (run x t)) ∧ (∀ t, ¬song x t) := by
  have g (t : Nat) (i : Int) (v : i≤20) := h.unchanged (t:=t) (Or.inl rfl) v
  exact ⟨g,fun t => silent (g t), fun _ => unheard fun t _ => g t 0 (by decide)⟩

end Rule30.ForwardLoom.Drum
