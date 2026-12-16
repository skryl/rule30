import Rule30.PentaTollEyeRun

/-! The open return changes neither the launch geometry nor
the interval on which the low guard and the clock are read. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
set_option Elab.async false
variable {x y : Row} {q : Bool} {k t : Nat} {a : Rule30.Two.Feedback.Five.State}

theorem Boarding.quiet (g : Boarding x y q) (l : 325≤t) (r : t≤905) :
    run x t sensor=false := by
  have z := (Holly.Home.sent (y:=cold (arm (endTape y))) g).base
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

theorem Takes.quiet (g : Takes x y a) (l : 325≤t) (r : t≤905) :
    run x t sensor=false := by
  rcases g with s|⟨q,rfl,s⟩
  · exact s.quiet l r
  exact s.quiet l r

theorem Takes.free (g : Takes x y a) : Corridor (start x) 5752 (label (seat a)) := by
  rcases g with s|⟨q,rfl,s⟩
  · exact s.takeoff.free
  rw [maps]
  exact s.takeoff.free

theorem Takes.shows (g : Takes x y 2) : detector.fires (run x 965) := by
  rcases g with s|⟨q,e,_⟩
  · exact s.shows
  cases q <;> contradiction

structure Watch (x : Row) (v : Nat → Rule30.Two.Feedback.Five.State) : Prop where
  starts : ∀k,∃y,Takes (fixed (run x (depart k))) y (v k)

variable {v : Nat → Rule30.Two.Feedback.Five.State}

theorem Watch.blank (h : Watch x v) (k : Nat) (l : 325≤t) (r : t≤905) :
    run x (depart k+t) (-5590)=false := by
  obtain ⟨y,g⟩ := h.starts k
  have q := g.quiet l r
  rw [fixed,Fir.view_run] at q
  rw [run_add]
  exact q

theorem Watch.hears (h : Watch x v) (k u : Nat) (l : u≤52117) :
    run x (anchor k+u) (-5590)=beat (label (seat (v k))) u := by
  obtain ⟨y,g⟩ := h.starts k
  have q := g.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,Fir.view,←run_add,fixed,Fir.view_run] at q
  rw [show anchor k+u=depart k+(965+u) by unfold anchor depart;omega,run_add]
  exact q

theorem Watch.shows (h : Watch x v) (e : v k=2) : plate.fires (run x (anchor k)) := by
  obtain ⟨y,g⟩ := h.starts k
  rw [e] at g
  rw [show anchor k=depart k+965 by unfold anchor depart;omega,run_add,shifted]
  exact g.shows

end Rule30.Penta.Toll.Eye
