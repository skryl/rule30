import Rule30.MovingReelRetryLine

/-! The long approach also sweeps across the stationary detector.
A finite band of the fourteen-cell field determines the sensor
trace even before contact, including any waiting time. -/
namespace Rule30.MovingReel
open Routing.Sync (slide Strip undo)

theorem field.band {s a b : Int} {x : Row} {t : Nat}
    (h : ∀i,a≤i → i≤b → run x t i=run (field s) t i)
    (u : Nat) (l : u≤t) :
    ∀ i,a≤i → i≤b-17*↑(t-u) → run x u i=run (field s) u i := by
  induction t generalizing b with
  | zero =>
    have : u=0 := by omega
    subst u
    exact fun i e g => h i e (by omega)
  | succ t ih =>
    by_cases z : u=t+1
    · subst u
      exact fun i e g => h i e (by omega)
    rw [show b-17*↑(t+1-u:Nat)=b-17-17*↑(t-u) by omega]
    apply ih (l:=by omega)
    intro i r m
    obtain ⟨j,w,v,g⟩ := field.mark s t i
    have q : Strip (slide (run (field s) t) 1) (slide (run x t) 1)
        (slide (run x t) 1) i (j+3) := by
      refine ⟨fun _ _ => rfl,?_⟩
      intro k l f
      rw [slide,slide,←run_add,←run_add]
      exact h _ (by omega) (by omega)
    exact (undo q g (by omega)).base _ (by omega) w

namespace Retry
open HiddenTile.Holly.Home

def lead (a m : Nat) := a+10*m
def tune (a m : Nat) := 12+dest m-5*↑a

structure Journey (x : Row) (a m : Nat) (v : Bool) : Prop where
  room : 17*a+600≤6*m
  start : Courier (run x a) m v

variable {x : Row} {a m t : Nat} {v : Bool}

theorem Journey.early (h : Journey x a m v) (t : Nat) (l : t≤a) :
    run x t (-948)=field (tune a m+5*↑t) (-948) := by
  have e (i : Int) (u : dest m-16*↑m≤i) (w : i≤dest m-32) :
      run x a i=run (field (tune a m)) a i := by
    rw [field.orbit,show tune a m+5*↑a=12+dest m by unfold tune;omega]
    exact h.start.segment i u w
  have z := h.room
  rw [←field.orbit]
  exact field.band e t l _ (by unfold dest;omega) (by unfold dest;omega)

theorem Journey.tone (h : Journey x a m v) (t : Nat) (l : t+1000≤lead a m) :
    run x t (-948)=field (tune a m+5*↑t) (-948) := by
  by_cases e : t≤a
  · exact h.early t e
  rw [show t=a+(t-a) by omega,run_add,h.start.tone _ (by unfold lead at l;omega),
    show tune a m+5*↑(a+(t-a):Nat)=12+dest m+5*↑(t-a:Nat) by unfold tune;omega]

theorem Journey.exclude (h : Journey x a m v) (g : watch x t) : lead a m<t+1014 := by
  apply Decidable.byContradiction
  intro u
  have l := g 0 (by decide)
  have r := g 14 (by decide)
  rw [h.tone _ (by omega),show Nine.beat 0 0=false by decide,field] at l
  rw [h.tone _ (by omega),show Nine.beat 0 14=true by decide,field,
    show (tune a m+5*↑(t+14:Nat)- -948)%14=(tune a m+5*↑(t+0:Nat)- -948)%14 by omega,l] at r
  contradiction

end Retry
end Rule30.MovingReel
