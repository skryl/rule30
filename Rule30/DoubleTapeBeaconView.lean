import Rule30.DoubleTapeBeaconDelay

/-! The two columns are west of all uncertain data. Use the
fresh lower tape after each geometric return to shorten the
light cones, including for two different commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback.Five
set_option Elab.async false

def elapsed (n : Nat) := 8017+5973*n
def width (n : Nat) := 15759+5420*n
def seek (x : Row) (n : Nat) := Guarded.after x (elapsed n) (width n)

variable {x y : Row} {n t : Nat}

theorem Ready.seek (h : Ready x) (n : Nat) (le : n≤14) :
    LeftEq (Beacon.seek x n) (route (14-n) material) ∧ Beacon.seek x n 1=true := by
  induction n with
  | zero =>
    have a := (Ring.body.send h.input h.2).2.1
    rw [time] at a
    obtain ⟨_,l,_,b⟩ := Guarded.go (Guarded.delay 6703) a.1 a.2.2
    rw [Guarded.delay.ticks,Guarded.delay.cells,Guarded.after_after] at l b
    exact ⟨l,b⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [show 14-n=14-(n+1)+1 by omega,route] at a
    obtain ⟨_,l,_,v⟩ := Ring.east.send a b
    have r : LeftEq (Guarded.after (Beacon.seek x n) 5973 5420)
          (route (14-(n+1)) material) ∧ Guarded.after (Beacon.seek x n) 5973 5420 1=true := ⟨l,v⟩
    rw [Beacon.seek,Guarded.after_after,show elapsed n+5973=elapsed (n+1) by unfold elapsed;omega,
        show width n+5420=width (n+1) by unfold width;omega] at r
    exact r

theorem Ready.west (h : Ready x) (n : Nat) (le : n≤14) (i : Int) (lt : i< -7742+553*n) :
    run x (elapsed n) i=route (14-n) material (i-↑(elapsed n)+↑(width n)) := by
  have e := (h.seek n le).1 (i-↑(elapsed n)+↑(width n)) (by unfold elapsed width;omega)
  rwa [Beacon.seek,Guarded.after,shift,frame,
    show i-↑(elapsed n)+↑(width n)+ -↑(width n)+↑(elapsed n)=i by omega] at e

theorem Ready.column (h : Ready x) (g : Ready y) (lt : t<period)
    (i : Int) (lo : i≤ -13999) : run x t i=run y t i := by
  by_cases e : t<8017
  · apply light_cone
    intro j _ _
    exact (h.1 _ (by omega)).trans (g.1 _ (by omega)).symm
  let n := (t-8017)/5973
  have u : n≤14 := by unfold n;unfold period at lt;omega
  have d : t=elapsed n+(t-8017)%5973 := by unfold elapsed n;omega
  rw [d,run_add,run_add]
  apply light_cone
  intro j _ _
  exact (h.west n u j (by omega)).trans (g.west n u j (by omega)).symm

theorem Ready.window (h : Ready x) (g : Ready y) (lt : t<period) :
    watch x t=watch y t := by
  rw [watch,watch,h.column g lt _ (by decide),h.column g lt _ (by decide)]

theorem watch.later (x : Row) (t u : Nat) : watch x (t+u)=watch (run x t) u := by
  rw [watch,watch,run_add]

theorem Ready.rotate (h : Ready x) (g : Ready y) (t : Nat) :
    watch x t=watch y (t%period) := by
  have eq : period*(t/period)+t%period=t := by rw [Nat.add_comm,Nat.mod_add_div]
  have e := (h.cycle (t/period)).1.window g (Nat.mod_lt t (by decide : 0<period))
  rwa [←watch.later,eq] at e

theorem Ready.same (h : Ready x) (g : Ready y) (t : Nat) : watch x t=watch y t :=
  (h.rotate g t).trans (g.rotate g t).symm

theorem Ready.periodic (h : Ready x) (t : Nat) : watch x (t+period)=watch x t := by
  rw [Nat.add_comm,watch.later]
  exact h.next.2.1.same h t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
