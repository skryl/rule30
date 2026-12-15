import Rule30.DoubleRelayFramePairLive

/-!
An observed program run on a physical sequence of complete frames
gives the source simulation, including silence between instructions.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Wire (At Tape site flow)

variable {m n : Nat} {s z : Config} {x : Row} {q r : Bool} {ds : Tape}
variable {rs vs : List Item} {j : Int}

theorem Run.split (e : Run s (rs++vs) z) : ∃ t, Run s rs t ∧ Run t vs z := by
  induction rs generalizing s with
  | nil => exact ⟨s,.nil _,e⟩
  | cons c rs ih =>
    rw [List.cons_append] at e
    cases e with
    | more a v =>
      obtain ⟨t,b,g⟩ := ih v
      exact ⟨t,.more a b,g⟩

theorem tail (a : At m x ds q) (e : 11≤ds.length) :
    At m (run x 143) (ds.drop 11) (flow (ds.take 11) q) := by
  have h : At m x (ds.take 11++ds.drop 11) q := by rw [List.take_append_drop];exact a
  have g := consume h
  rw [List.length_take,Nat.min_eq_left e] at g
  exact g

theorem Observed.live (h : Observed x j n rs) (a : At m x ds q)
    (l : ds.length=11*n) (p : j=site m ds.length)
    (d : flow ds q=r) (e : Run s rs (finish r)) : Live s x := by
  induction h generalizing s ds q with
  | @done x j _ =>
    rw [p] at e
    apply Live.start a (by omega) e
    have g := tail a (by omega)
    rw [List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega),d] at g
    exact Live.terminal (r:=r) g.report.ever
  | @step x j n rs _ _ ih =>
    rw [p] at e
    obtain ⟨t,f,g⟩ := e.split
    apply Live.start a (by omega) f
    apply ih (tail a (by omega)) _ _ _ g
    · rw [List.length_drop];omega
    · rw [p,List.length_drop];unfold site Window.center;omega
    · rw [←joined,List.take_append_drop,d]

theorem installed {xs bs : Fixed.Bits} {b l : Bool} (e : bs=[] ∨ Frame.Peak bs)
    (a : At m x (deck xs bs b l) false) :
    sim.Rel (entry (value xs) (value (l::b::bs))) x := by
  obtain ⟨rs,h,g⟩ := complete e a
  exact h.live a (exactSize _ _ _ _) rfl (outcome e _ _ _) g

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
