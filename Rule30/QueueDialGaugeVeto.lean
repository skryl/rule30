import Rule30.QueueDialGaugeSharing

/-! One diagnostic west-seam flip immediately before or immediately after the first scan can force either answer at the same two observation dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def change (x : Row) := Flare.Copy.flip x (-1)

theorem seam (x : Row) (t : Nat) : frame (change x) t (-1)≠frame x t (-1) := by
  have h : Rightmost (change x) x (-1) := by
    refine ⟨by simp [change,Flare.Copy.flip],?_⟩
    intro i l;rw [change,Flare.Copy.flip,if_neg (by omega)]
  exact (Ruler.front h t).1

theorem immediate {x : Row} (g : x (-1)≠rail (-1)) (i : Int) :
    seek (-1) x rail i ↔ i= -1 := by
  constructor
  · rintro ⟨a,_,c⟩
    by_cases h : i= -1
    · exact h
    exact False.elim (g (c _ (by omega) (by omega)))
  rintro rfl
  exact ⟨by omega,g,by intro a l r;omega⟩

def switch (x : Row) (h : Nat) :=
  let y := frame (change x) (h*2)
  ∀c,(order x y c ↔ c=true) ∧ (order (change x) y c ↔ c=false)

theorem force {x : Row} {i : Int} {h : Nat} (l : i< -1)
    (e : ∀a,seek (-1) x rail a ↔ a=i)
    (f : frame x (h*2) (-1)=rail (-1)) : switch x h := by
  have s := ((e i).mpr rfl).2.2 _ l (Int.le_refl _)
  have g : change x (-1)≠rail (-1) := by simp [change,Flare.Copy.flip,s]
  have r : frame (change x) (h*2) (-1)≠rail (-1) := by rw [←f];exact seam _ _
  intro c
  simp [order,e,immediate g,immediate r,l]

theorem seamTest (p : CTS.Program) (w : Word) (j : Nat) (l : Bearing.level p w≤j+1)
    (b : Bool) (v : Word) :
    switch ((unitClock p w).row (release (j+1) (b::v)+2^(j+1)*4)) (2^(j+1)) := by
  let q := unitClock p w
  have g (k : Nat) (h : j+1<k) : q.tap k< -1 := by
    have f : q.tap (j+1)<0 := negative p w _ l
    have u := q.decreasing h
    omega
  apply force (g (Cursor.atFour j b) (by cases b <;> simp [Cursor.atFour]))
      (fun a => (witness p w j l b v a 0).1)
  rw [Gong.relative q rfl,Nat.add_assoc,show 2^(j+1)*4+2^(j+1)*2=2^(j+1)*6 by omega]
  exact ((witness p w j l b v 0 _).2.mpr rfl).2.2 _
    (g (Cursor.atSix j b) (by cases b <;> simp [Cursor.atSix])) (Int.le_refl _)

theorem intervention (p : CTS.Program) (w : Word) (n : Nat) (live : flow p w n≠[]) :
    switch (frame (root p w) (age p w n+front p w n*4)) (front p w n) := by
  have f := Cursor.starts p w
  let j := Cursor.initial p w+3*n
  have r : rank p w n=j+1 := by unfold j rank;omega
  rw [member,age,front,r]
  cases y : flow p w n with
  | nil => exact False.elim (live y)
  | cons b v => exact seamTest p w _ (by unfold j;omega) b v

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
