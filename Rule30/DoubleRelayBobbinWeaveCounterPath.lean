import Rule30.DoubleRelayBobbinWeaveCounterPathDefs

/-! Every nonterminal two-counter instruction takes a positive number
of controller rounds. An unbounded run therefore covers every tick,
including the rounds strictly inside an instruction. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {α Q : Type} {c : Track.Controller α} {x y : List α}

theorem Path.duration (a : Path c x y) :
    ∃n,0<n ∧ iterateSource (Track.step c) x n=y ∧
      ∀j,j<n → Track.Ready c (iterateSource (Track.step c) x j) := by
  induction a with
  | single h =>
    refine ⟨1,by decide,h.step,?_⟩
    intro j l
    rw [show j=0 by omega];exact h.ready
  | cons h _ ih =>
    obtain ⟨n,_,d,u⟩ := ih
    refine ⟨n+1,by omega,by rw [iterateSource,h.step,d],?_⟩
    intro j l
    cases j with
    | zero => exact h.ready
    | succ j => rw [iterateSource,h.step];exact u _ (by omega)

private theorem follow (c : Track.Controller α) (w : List α) (m n : Nat) :
    iterateSource (Track.step c) w (m+n)=
      iterateSource (Track.step c) (iterateSource (Track.step c) w m) n := by
  induction m generalizing w with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,iterateSource];exact ih _

private theorem exhausted (c : Track.Controller α) (t : Nat) :
    iterateSource (Track.step c) [] t=[] := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem transfer (p : Program Q) (c : Track.Controller α)
    (encode : Two.Config Q → Nat → List α) (fits : Two.Config Q → Nat → Prop)
    (present : ∀s k,fits s k → encode s k≠[])
    (halt : ∀s k,fits s k → Two.stopped p s → Move c (encode s k) [])
    (advance : ∀s k,fits s k → ¬Two.stopped p s →
      fits (Two.step p s) (k+1) ∧ Path c (encode s k) (encode (Two.step p s) (k+1)))
    (s : Two.Config Q) (k : Nat) (h : fits s k) :
    Safe c (encode s k) ∧
      (Halts (Track.step c) (·=[]) (encode s k) ↔ Halts (Two.step p) (Two.stopped p) s) := by
  have check (t : Nat) (s : Two.Config Q) (k : Nat) (h : fits s k) :
      let v := iterateSource (Track.step c) (encode s k) t
      (v≠[] → Track.Ready c v) ∧ (v=[] → Halts (Two.step p) (Two.stopped p) s) := by
    dsimp only
    induction t using Nat.strongRecOn generalizing s k with
    | ind t ih =>
      by_cases z : Two.stopped p s
      · have a := halt s k h z
        refine ⟨?_,fun _ => ⟨0,z⟩⟩
        cases t with
        | zero => exact fun _ => a.ready
        | succ t => rw [iterateSource,a.step,exhausted];exact fun l => False.elim (l rfl)
      obtain ⟨f,a⟩ := advance s k h z
      obtain ⟨d,l,w,u⟩ := a.duration
      by_cases b : t<d
      · have v := u t b
        exact ⟨fun _ => v,fun g => False.elim (v.1 g)⟩
      have e := ih (t-d) (by omega) _ _ f
      rw [show t=d+(t-d) by omega,follow,w]
      refine ⟨e.1,fun g => ?_⟩
      obtain ⟨n,a⟩ := e.2 g
      exact ⟨n+1,a⟩
  refine ⟨fun t => (check t s k h).1,?_,?_⟩
  · rintro ⟨t,d⟩
    by_cases z : t=0
    · subst t;exact False.elim (present s k h d)
    exact (check t s k h).2 d
  rintro ⟨n,d⟩
  induction n generalizing s k with
  | zero => exact ⟨1,(halt s k h d).step⟩
  | succ n ih =>
    by_cases z : Two.stopped p s
    · exact ⟨1,(halt s k h z).step⟩
    obtain ⟨f,a⟩ := advance s k h z
    obtain ⟨m,_,g,_⟩ := a.duration
    obtain ⟨t,e⟩ := ih _ _ f d
    exact ⟨m+t,by rw [follow,g];exact e⟩

end Rule30.DoubleRelay.Bobbin.Weave.Counter
