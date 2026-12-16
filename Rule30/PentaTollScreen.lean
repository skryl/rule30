import Rule30.PentaTollClock

/-! A sensor history is certified from disjoint unedited flight
intervals only. This also permits diagnostics in the intervening
computation, including an intervention inside a turn. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rule30.Two.Feedback.Five (State)
set_option Elab.async false

abbrev Film := Nat → Row
def matchAt (m : Film) (t : Nat) := ∀u,u<18080 → m (t+u) (-5590)=beat 0 u

structure Screen (m : Film) (v : Nat → State) : Prop where
  starts : ∀k,∃y,Boarding (fixed (m (depart k))) y (v k)
  free : ∀k j,j≤53082 → m (depart k+j)=run (m (depart k)) j

variable {x y : Row} {a : State} {k t : Nat} {m : Film} {v : Nat → State}
  {p : Program} {s : Nat → State} {n : Nat}

theorem Ready.screen (h : Ready x p n (s 0)) (g : Runs p n s) :
    Screen (run x) (fun k => s (k+1)) :=
  ⟨fun k => ⟨_,h.flight g k⟩,fun _ _ _ => run_add ..⟩

theorem Boarding.quiet (g : Boarding x y a) (l : 325≤t) (r : t≤905) :
    run x t sensor=false := by
  have z := (sent (y:=cold (arm 5752 (endTape y))) g).base
  have e : run (Recurrent.frame x 25) (t-325) (-700)=run (fun _ => false) (t-325) (-700) := by
    apply light_cone
    intro j l u
    rw [z _ (by omega),cold,if_neg (by omega)]
  have b (u : Nat) (j : Int) : run (fun _ => false) u j=false := by
    induction u generalizing j with
    | zero => rfl
    | succ r ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show t=13*25+(t-325) by omega,resume]
  exact e

theorem Screen.blank (h : Screen m v) (k : Nat) (l : 325≤t) (r : t≤905) :
    m (depart k+t) (-5590)=false := by
  obtain ⟨y,g⟩ := h.starts k
  have q := g.quiet l r
  rw [fixed,Fir.view_run] at q
  rw [h.free _ _ (by omega)]
  exact q

theorem Screen.hears (h : Screen m v) (k u : Nat) (l : u≤52117) :
    m (anchor k+u) (-5590)=beat (label (seat (v k))) u := by
  obtain ⟨y,g⟩ := h.starts k
  have q := g.takeoff.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,Fir.view,←run_add,fixed,Fir.view_run] at q
  rw [show anchor k+u=depart k+(965+u) by unfold anchor depart;omega,h.free _ _ (by omega)]
  exact q

theorem Screen.shows (h : Screen m v) (e : v k=2) : plate.fires (m (anchor k)) := by
  obtain ⟨y,g⟩ := h.starts k
  rw [e] at g
  rw [show anchor k=depart k+965 by unfold anchor depart;omega,h.free _ _ (by decide),shifted]
  exact g.shows

theorem Screen.pulse (h : Screen m v) (k : Nat) :
    m (mark k) (-5590)=decide (v k≠2) := by
  rw [show mark k=anchor k+326 by unfold mark anchor;omega,h.hears _ _ (by decide)]
  exact (by decide : ∀v : State,beat (label (seat v)) 326=decide (v≠2)) _

end Rule30.Penta.Toll
