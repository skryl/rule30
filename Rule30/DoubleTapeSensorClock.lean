import Rule30.DoubleTapeSensorLoop

/-! The probe and the command can both vary between cycles.
The two distant clock columns remain independent of both. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Beacon (watch)
set_option Elab.async false

def elapsed (n : Nat) := 7995+5973*n
def width (n : Nat) := 15715+5420*n
def seek (x : Row) (n : Nat) := Guarded.after x (elapsed n) (width n)
def atTurn (x : Row) (n : Nat) := run x (period*n)

variable {x y : Row} {n t : Nat}

theorem Ready.all (h : Ready x) (n : Nat) : Ready (atTurn x n) := by
  unfold atTurn
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.next.1

theorem Ready.dark (h : Ready x) : watch x 1314=(false,false) := by
  have a := (Ring.body.send h.input h.2).2.1
  rw [Beacon.time] at a
  have z := Beacon.zeros (n:=6681) (y:=Beacon.route 14 (gate material)) a.1 a.2.2
  have p := z (-12961) (by decide) (by decide)
  have q := z (-12960) (by decide) (by decide)
  rw [Guarded.after,shift,frame,show (-12961:Int)+ -↑(2353:Nat)+↑(1314:Nat)= -14000 by decide] at p
  rw [Guarded.after,shift,frame,show (-12960:Int)+ -↑(2353:Nat)+↑(1314:Nat)= -13999 by decide] at q
  rw [watch,p,q]

theorem Ready.route (h : Ready x) (n : Nat) (le : n≤14) :
    LeftEq (seek x n) (Beacon.route (14-n) (gate material)) ∧ seek x n 1=true := by
  induction n with
  | zero =>
    have a := (Ring.body.send h.input h.2).2.1
    rw [Beacon.time] at a
    obtain ⟨_,l,_,b⟩ := Guarded.go (Guarded.delay 6681) a.1 a.2.2
    rw [Guarded.delay.ticks,Guarded.delay.cells,Guarded.after_after] at l b
    exact ⟨l,b⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [show 14-n=14-(n+1)+1 by omega,Beacon.route] at a
    obtain ⟨_,l,_,v⟩ := Ring.east.send a b
    have r : LeftEq (Guarded.after (seek x n) 5973 5420)
          (Beacon.route (14-(n+1)) (gate material)) ∧
        Guarded.after (seek x n) 5973 5420 1=true := ⟨l,v⟩
    rw [seek,Guarded.after_after,show elapsed n+5973=elapsed (n+1) by unfold elapsed;omega,
        show width n+5420=width (n+1) by unfold width;omega] at r
    exact r

theorem Ready.west (h : Ready x) (g : Ready y) (n : Nat) (le : n≤14)
    (i : Int) (lt : i< -7720+553*n) :
    run x (elapsed n) i=run y (elapsed n) i := by
  have e := ((h.route n le).1.trans (g.route n le).1.symm)
    (i-↑(elapsed n)+↑(width n)) (by unfold elapsed width;omega)
  simp only [seek,Guarded.after,shift,frame,
    show i-↑(elapsed n)+↑(width n)+ -↑(width n)+↑(elapsed n)=i by omega] at e
  exact e

theorem Ready.column (h : Ready x) (g : Ready y) (lt : t<period)
    (i : Int) (lo : i≤ -13999) : run x t i=run y t i := by
  by_cases e : t<7995
  · exact light_cone (fun _ _ _ => h.1.trans g.1.symm _ (by omega))
  let n := (t-7995)/5973
  have u : n≤14 := by unfold n;unfold period at lt;omega
  have d : t=elapsed n+(t-7995)%5973 := by unfold elapsed n;omega
  rw [d,run_add,run_add]
  exact light_cone (fun _ _ _ => h.west g n u _ (by omega))

theorem Ready.rotate (h : Ready x) (g : Ready y) (t : Nat) :
    watch x t=watch y (t%period) := by
  have a := h.all (t/period)
  have l := Nat.mod_lt t (by decide : 0<period)
  have e : watch (atTurn x (t/period)) (t%period)=watch y (t%period) := by
    rw [watch,watch,a.column g l _ (by decide),a.column g l _ (by decide)]
  rwa [atTurn,←Beacon.watch.later,Nat.add_comm (period*(t/period)),Nat.mod_add_div] at e

set_option maxRecDepth 4096 in
private theorem trial : ∀ i : Fin 303, 2≤i.val → period%i.val≠0 := by decide +kernel

theorem Ready.phase (h : Ready x) (matchTurn : ∀ u, u<period → watch x (t+u)=watch x u) :
    period ∣ t := by
  apply Beacon.watch.phase (by decide) (by decide) trial (h.rotate h) _
    (Beacon.watch.varies h.2 h.dark) matchTurn
  intro u
  rw [h.rotate h (u+period),Nat.add_mod_right]
  exact (h.rotate h u).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
