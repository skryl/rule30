import Rule30.DoubleRelaySkipLive

/-!
A complete observed trace and the same guarded lower program
determine a live simulation at every frame boundary. We need
this for both sides of a physical intervention.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site flow)
open Fixed (Bits)

variable {m n : Nat} {s : Config} {x : Row} {q r : Bool} {ds : Tape}
variable {rs : List Item} {j : Int} {bs : Bits}

theorem Observed.live (h : Observed x j n rs) (a : At m x ds q)
    (l : ds.length=11*n) (p : j=site m ds.length)
    (d : flow ds q=r) (e : Run s rs (finish r)) : Live s x := by
  induction h generalizing s ds q with
  | @done x j _ =>
    rw [p] at e
    apply Live.start a (by omega) e
    have g := Pair.tail a (by omega)
    rw [List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega),d] at g
    exact Live.terminal (r:=r) g.report.ever
  | @step x j n rs _ _ ih =>
    rw [p] at e
    obtain ⟨t,f,g⟩ := e.split
    apply Live.start a (by omega) f
    apply ih (Pair.tail a (by omega)) _ _ _ g
    · rw [List.length_drop];omega
    · rw [p,List.length_drop];unfold site Window.center;omega
    · rw [←joined,List.take_append_drop,d]

def Valid (ps : List Task) := ∃ p, Task.finish ∉ p ∧ ps=p++[.finish]

variable {ps vs : List Task} {u : Task} {ys : Bits}

theorem Valid.add (h : Valid ps) (e : Task.finish ∉ vs) : Valid (vs++ps) := by
  obtain ⟨p,e',rfl⟩ := h
  exact ⟨vs++p,by simp [e,e'],by rw [List.append_assoc]⟩

theorem Many.safe (h : Many u n ps) (a : Task.finish≠u) : Task.finish ∉ ps := by
  induction h with
  | nil => simp
  | idle _ ih => simp [ih]
  | more _ ih => simp [a,ih]

theorem safe (u : Task) (bs : Bits) (e : Task.finish≠u) :
    Task.finish ∉ bank u bs 1 := (strip u bs).safe e

theorem safeIntro (ys : Bits) : Task.finish ∉ introY ys := by
  cases ys <;> simp [introY,prep,optional,safe]

theorem safeLevels (ys : Bits) : Task.finish ∉ levels ys := by
  induction ys with
  | nil => simp [levels]
  | cons b bs ih =>
    cases bs with
    | nil => simp [levels]
    | cons c bs => rw [levels];simp [level,front,back,ih,safe]

theorem validRoute (ys : Bits) : Valid (route ys) := ⟨_,safeLevels ys,rfl⟩

theorem validPlan (h : Many .turn n ps) (ys : Bits) : Valid (plan ps ys) :=
  ((validRoute ys).add (safeIntro ys)).add (h.safe (by decide))

structure Track (m : Nat) (x : Row) (ps : List Task) (q : Bool) (s : Config) (r : Bool) : Prop where
  ready : At m x (tape ps) q
  coupled : Live s x
  seen : Observed x (site m (tape ps).length) ps.length (messages ps q)
  stage : Stage s q ps (finish r) r

theorem track (h : At m x (tape ps) q) (e : Valid ps)
    (g : Stage s q ps (finish r) r) : Track m x ps q s r := by
  obtain ⟨p,a,rfl⟩ := e
  have f := trace a h
  have w := strand (p++[.finish]) q
  exact ⟨h,f.live h w.1 rfl (w.2.trans g.update) g.move,f,g⟩

theorem levelTrack (e : Frame.Peak ys) (h : At m x (tape (route ys)) q) :
    Track m x (route ys) q (current ys q) (outcome ys q) :=
  track h (validRoute _) (follow e q)

theorem startTrack (a : Many .turn n ps) (e : ys=[] ∨ Frame.Peak ys)
    (h : At m x (tape (plan ps ys)) q) :
    Track m x (plan ps ys) q (test q n (value ys)) (answer ys (Layout.flip q n)) :=
  track h (validPlan a _) (program a e q)

theorem shift {t : Config} (h : At m x (tape (ps++vs)) q) (g : Stage s q ps t r) :
    At m (run x (143*ps.length)) (tape vs) r := by
  rw [tape,List.flatMap_append] at h
  rw [←g.update]
  exact walk h

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
