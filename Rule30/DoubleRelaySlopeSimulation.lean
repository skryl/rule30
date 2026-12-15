import Rule30.DoubleRelaySlopeLive

/-!
The same lower command cells work for either incoming mode. Both
the credit and subsequent debit stages are live simulation states,
with the exact unequal balances selected by the physical mode.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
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

structure Track (m : Nat) (x : Row) (p : List Frame.Role) (q : Bool) (s : Config) : Prop where
  ready : At m x (Frame.deck p) q
  coupled : Live s x
  seen : Observed x (site m (Frame.deck p).length) p.length (labels (Frame.parts p) q)
  run : Run s (labels (Frame.parts p) q) (finish (flow (Frame.deck p) q))

theorem track {p : List Frame.Role} {k : Part} (h : At m x (Frame.deck p) q)
    (v : Blocks.Order k (Frame.parts p))
    (a : Observed x (site m (Frame.deck p).length) p.length (labels (Frame.parts p) q)) :
    Track m x p q (start k q) := by
  have z := follow v q
  rw [←(Frame.fits _).flow] at z
  exact ⟨h,a.live h (Frame.length p) rfl rfl z,a,z⟩

theorem returnScan (e : bs=[] ∨ Frame.Peak bs) (h : At m x (Frame.deck (Frame.suffix bs)) q) :
    Track m x (Frame.suffix bs) q (scan (value bs) 0 q) := by
  rw [←arrival]
  exact track h (Frame.continuation e) (traceSuffix h)

theorem returnLevel (e : Frame.Peak bs) (h : At m x (Frame.deck (Frame.plan bs)) q) :
    Track m x (Frame.plan bs) q (returnTo (value bs) q) := by
  cases bs with
  | nil => exact False.elim (e.nonempty rfl)
  | cons b bs =>
    have u : bs=[] ∨ Frame.Peak bs := by
      cases e with
      | one => exact .inl rfl
      | more _ p => exact .inr p
    have z := track h (Frame.ordered b bs u) (trace (Frame.noStop _) h)
    rw [start,show sum (value bs) b=value (b::bs) by rw [value];unfold sum;omega] at z
    exact z

theorem join {ps : List Pair.Task} (h : At m x (Pair.tape ps++ds) q)
    (g : Observed (run x (143*ps.length)) (site m ds.length) n rs) :
    Observed x (site m (Pair.tape ps++ds).length) (ps.length+n) (messages ps q++rs) := by
  induction ps generalizing x q with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact g
  | cons p ps ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add] at g
    change At m x ((p.record++Pair.tape ps)++ds) q at h
    rw [List.append_assoc] at h
    have a := active h
    have v := ih (Pair.move h) g
    rw [←Pair.drift m p] at v
    change Observed x (site m ((p.record++Pair.tape ps)++ds).length) _ _
    rw [List.append_assoc,List.length_cons,Nat.succ_add,messages,List.append_assoc,←a.2]
    exact .step a.1 v

theorem complete {xs : Bits} {b l : Bool} (e : bs=[] ∨ Frame.Peak bs)
    (h : At m x (Pair.deck xs bs b l) false) :
    ∃ rs : List Item,
      Observed x (site m (Pair.deck xs bs b l).length) (Pair.count xs.length (b::bs).length) rs ∧
      Run (entry (value xs) (value (l::b::bs))) rs
        (finish (mix (tm (value (l::b::bs))) (Pair.low (value xs)))) := by
  rw [Pair.deck] at h
  have a := Pair.walk h
  rw [(Pair.program xs bs b l).2] at a
  have v := returnScan e a
  have z := join h v.seen
  rw [Pair.frames] at z
  have f := (program xs bs b l).join v.run
  rw [Frame.result e,Pair.answer] at f
  exact ⟨_,z,f⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
