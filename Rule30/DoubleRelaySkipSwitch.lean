import Rule30.DoubleRelaySkipMeasure

/-!
The last signed arithmetic write of every frame can be changed
by a one-site intervention. The strict lower row, every input tag
and the global receiver date survive. The next two candidate
heads see opposite bits after just two ticks.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site flow)
open Recurrent (toggle)

def edit (x : Row) (s : Int) : Row := toggle (run x 141) (s-97)

variable {m t : Nat} {u : Task} {x y : Row} {q r : Bool} {ds vs : Tape}

theorem lower (h : At m x ds q) (g : At m y ds r) :
    let s := site m ds.length
    (∀ j<s,x j=y j) ∧ read x s=read y s := by
  have a (j : Int) (l : j<site m ds.length) : x j=y j := by
    have e := (h.live.base (j-site m ds.length) (by omega)).trans
      (g.live.base (j-site m ds.length) (by omega)).symm
    simpa only [Wire.view,Wire.localRow,Int.sub_add_cancel] using e
  refine ⟨a,?_⟩
  rw [read,read,a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega)]

theorem lowerAll (ps : List Task) (h : At m x (tape ps) q) (g : At m y (tape ps) r)
    (i : Nat) (l : i≤ps.length) :
    let s := site m (tape ps).length-99*↑i
    let a := run x (143*i)
    let b := run y (143*i)
    (∀ j<s,a j=b j) ∧ read a s=read b s := by
  induction ps generalizing q r i x y with
  | nil =>
    have z : i=0 := by simpa using l
    subst i;simpa [run] using lower h g
  | cons u ps ih =>
    rw [consTape] at h g ⊢
    cases i with
    | zero => simpa [run] using lower h g
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (143*i),run_add,run_add,
        show site m (u.record++tape ps).length-99*↑(i+1:Nat)=
          site m (u.record++tape ps).length-99-99*↑i by omega,drift]
      exact ih (move h) (move g) i (by simpa using l)

theorem armed (h : At m x (u.record++ds) q) :
    At m (run x 130) (u.command::ds) q := by
  rw [Task.record,List.append_assoc] at h
  have a := consume h
  rw [padLength,unchanged] at a
  exact a

theorem siteEnd (m : Nat) (u : Task) (ds : Tape) :
    site m (u.command::ds).length-7=site m (u.record++ds).length-97 := by
  rw [List.length_cons,List.length_append,cost]
  unfold site Window.center
  omega

theorem fired (h : At m x (u.record++ds) q) :
    let s := site m (u.record++ds).length
    run x 141 (s-97)=u.act q ∧ edit x s (s-97)=(!u.act q) ∧
    At m (run x 143) ds (u.act q) ∧ At m (run (edit x s) 2) ds (!u.act q) ∧
    Frame.Different (run x 143) (run (edit x s) 2) (s-99) := by
  have v := armed h
  have d := v.wrote
  rw [Wire.sign,←run_add,siteEnd,update] at d
  have g := v.force
  rw [Wire.changed,←run_add,siteEnd,update] at g
  refine ⟨d,?_,move h,g,?_⟩
  · dsimp only [edit];rw [toggle,if_pos rfl,d]
  rw [drift]
  exact Frame.agreement (move h) g

theorem history (a : At m x vs r) (v : At m (run x t) (u.record++ds) q) :
    Window.History x (t+141) (site m (u.record++ds).length-97)
      (flow ds (!u.act q)) (Wire.time m vs.length) := by
  have h := armed v
  rw [←run_add] at h
  have l := (synchronized a h).1
  rw [List.length_cons] at l
  have p : site m (u.record++ds).length-97≠2 := by
    rw [List.length_append,cost]
    have := Window.pinLarge (Wire.horizon m)
    unfold site Window.center
    omega
  apply Window.splice a.report (by unfold Wire.time;omega) p
  have f := h.forcedReport
  rw [Wire.changed,←run_add,siteEnd,update,show t+130+11=t+141 by omega] at f
  rw [show Wire.time m vs.length-(t+141)=
      2+13*ds.length+Window.lag (Wire.horizon m) by unfold Wire.time;omega]
  exact f

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
