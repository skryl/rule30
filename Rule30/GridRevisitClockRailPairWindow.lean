import Rule30.GridRevisitClockRailPairCounter
import Rule30.Odometer

/-!
The signal date carries the entire accepted count. The transient in
which the first hit can occur is shorter than the separation of
successive values. This decoding statement uses one additional
external subtraction. The yes/no signal itself needs no such step.
-/
namespace Rule30.Grid.Revisit.ClockRail.Pair
open Cap
open HiddenTile.Restart (Past Bar)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 1500

variable {x y : Row} {w p r t m : Nat}
open RingScan (steps steps_add)
variable {s n d i k j c : Nat}

theorem early (a : Layout s n d p r k m) (g : Line y s n d p i false)
    (h : s+d+date i false c+7=n+713*c) (l : t≤r) (u : t+1530≤d+date i false c) :
    Rule30.run (close y p r) t (-6)=nominal p r t := by
  have b := a.room
  have e := a.edge
  have x := a.phase
  have f : Fits i false c := by unfold Fits;omega
  rw [front p (by omega),nominal]
  by_cases w : t≤d
  · have z := remains (g.initial t) t (s+t+t+6) (by omega)
    rw [view _ _ _ _ (by omega),
      show ↑(s+t:Nat)+↑t-↑(s+t+t+6:Nat)=(-6:Int) by omega] at z
    rw [z,idle,idle,show (s+t+t+6-(t+n))%713=((-227-↑r+↑t:Int)%713).toNat%713 by omega]
  have z := (g.run.openEast t).peek (t:=t-d) (u:=0) f (by omega) (Or.inr (by omega))
  rw [←steps_add,Nat.add_sub_of_le (by omega),
    show home (t+n) i false c+(t-d)+0=s+t+t+6 by unfold home;omega,
    view _ _ _ _ (by omega),show ↑(s+t:Nat)+↑t-↑(s+t+t+6:Nat)=(-6:Int) by omega] at z
  rw [z,idle,←phase (p+t),←phase (t-d),show (p+t)%15=(t-d)%15 by omega,
    show (s+t+t+6-(t+n))%713=((-227-↑r+↑t:Int)%713).toNat%713 by omega]

theorem tooSoon (a : Layout s n d p r k m) (g : Line y s n d p i false)
    (e : m=i+218*j+44) (l : t+1530≤r-1913-10695*j) :
    ¬report (close y p r) t := by
  have z := a.edge
  have q := a.due
  have b := a.stock
  let u := k-15*j-3
  have time : r-1913-10695*j=d+date i false u := by
    simp only [date,speed,Bool.false_eq_true,if_false,u];omega
  have h : s+d+date i false u+7=n+713*u := by
    simp only [date,speed,Bool.false_eq_true,if_false,u];omega
  rintro ⟨v,start,out⟩
  rw [early a g h (by omega) (by omega)] at start out
  rw [show t=t-10695+10695 by omega,repeats,start] at out
  contradiction

def First (x : Row) (t : Nat) := report x t ∧ ∀u<t,¬report x u

theorem earliest (h : report x t) : ∃u≤t,First x u := by
  let hit := fun v : Nat => decide (10695≤v) && Rule30.run x (v-10695) (-6) &&
    !(Rule30.run x v (-6))
  have z (v : Nat) : hit v=true ↔ report x v := by
    simp [hit,report,and_assoc]
  obtain ⟨l,q,w⟩ := Odometer.first_spec hit t
  refine ⟨_,l,(z _).mp ?_,fun j b e => Bool.false_ne_true ((q j b).symm.trans ((z _).mpr e))⟩
  cases e : hit (Odometer.first hit t) with
  | true => rfl
  | false => rw [w e] at e; exact e.symm.trans ((z t).mpr h)

theorem window (a : Layout s n d p r k m) (g : Line y s n d p i false)
    (e : m=i+218*j+44) :
    ∃t,First (close y p r) t ∧ t≤r-1913-10695*j ∧ r-1913-10695*j<t+1530 := by
  obtain ⟨t,l,v⟩ := earliest (scale a g e)
  exact ⟨_,v,l,Nat.lt_of_not_le (fun w => tooSoon a g e w v.1)⟩

end Rule30.Grid.Revisit.ClockRail.Pair
