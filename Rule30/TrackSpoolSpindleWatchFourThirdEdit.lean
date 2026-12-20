import Rule30.TrackSpoolSpindleWatchFourThird

/-!
Changing one raw control at the moment it is used alters the
operation on the pair but leaves every later western cell intact.
Twelve nearby cells need a finite check. The others follow by
the ordinary light cone.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Third
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 55000
set_option maxHeartbeats 80000000
set_option Elab.async false

def revised (z : Row) (j : Int) (d : Bool) := HiddenTile.Cascade.set z (j-5) d
def edge (c : Bool) (u : Nat) := advance (4096*(plate c).code+u) 18%4096

theorem safe : ∀u : Fin 4096,edge true u.val=edge false u.val := by
  decide +kernel

theorem put : ∀c d : Bool,HiddenTile.Cascade.change (plate c).code 24 d=(plate d).code := by
  decide +kernel

variable {z : Row} {j : Int} {c : Bool} {q : State} {ps : List Part} {u : Nat}

theorem quiet (h : Port z j q) (p : Strip z (j-29) 29 (plate c).code)
    (b : Strip z (j-29-12) 12 u) (l : u<4096) :
    Strip (frame z 18) (j-29-12) 12 (edge false u) := by
  have x : Strip z j 7 0 := by
    intro i r
    rw [h.clear i (by omega),Nat.zero_testBit]
  have y : Strip z (j-29) 36 (plate c).code := by
    have a := HiddenTile.Pace.join p x (plate c).bound
    rw [Nat.mul_zero,Nat.zero_add] at a
    exact a
  have a := HiddenTile.Pace.join b y l
  have s : edge c u=edge false u := by
    cases c
    · rfl
    exact safe ⟨u,l⟩
  exact (steps a 18).trim (Nat.le_refl _) s

theorem installed (p : Strip z (j-29) 29 (plate c).code) (d : Bool) :
    Strip (revised z j d) (j-29) 29 (plate d).code := by
  have a := HiddenTile.Cascade.edit p 24 d
  rw [show j-29+↑(24:Nat)=j-5 by omega,put] at a
  exact a

theorem preserved (h : Port z j q) (d : Bool) : Port (revised z j d) j q := by
  intro i l
  rw [revised,HiddenTile.Cascade.set,if_neg (by omega),h i l]

theorem same (h : Port z j q) (p : Strip z (j-29) 29 (plate c).code) (d : Bool) :
    ∀i,i<j-29 → frame (revised z j d) 18 i=frame z 18 i := by
  intro i l
  by_cases r : i<j-29-12
  · exact distant _ _ (by omega) _
  obtain ⟨u,a,b⟩ := HiddenTile.Restart.packed z (j-29-12) 12
  have g : Strip (revised z j d) (j-29-12) 12 u := by
    intro k l
    rw [revised,HiddenTile.Cascade.set,if_neg (by omega),b k l]
  have f := quiet h p b a
  have v := quiet (preserved h d) (installed p d) g a
  let k := (i-(j-29-12)).toNat
  have t : k<12 := by unfold k;omega
  rw [show i=j-29-12+↑k by unfold k;omega,v k t,f k t]

theorem edit (h : Port z j q) (s : StripPlan.Ready z j (plate c::ps)) (d : Bool) :
    z (j-5)=c ∧ revised z j d (j-5)=d ∧ (∀i,i≠j-5 → revised z j d i=z i) ∧
    Triple (frame (revised z j d) 18) (j-29) q d ∧
    StripPlan.Ready (frame (revised z j d) 18) (j-29) ps := by
  have p : Strip z (j-29) 29 (plate c).code := s.first
  obtain ⟨a,_,b⟩ := issue h s
  refine ⟨a,by rw [revised,HiddenTile.Cascade.set,if_pos rfl],
    fun i t => by rw [revised,HiddenTile.Cascade.set,if_neg t],
    step (preserved h d) (installed p d),?_⟩
  intro i l
  rw [same h p d _ (by omega)]
  exact b i l

end Rule30.TrackSpool.Spindle.Watch.Four.Third
