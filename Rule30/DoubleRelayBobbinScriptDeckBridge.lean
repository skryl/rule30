import Rule30.DoubleRelayBobbinScriptDeckInput

/-! Controller path transfer for an arbitrary source state type. A legal finite boot sequence can be attached before the ordinary loop. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

variable {α : Type} {c : Controller α} {x y : List α}

/-- Legal finite initialization can precede any safe run. No earlier
round empties, and the later tape is exactly the requested one. -/
theorem follow (c : Controller α) (w : List α) (m n : Nat) :
    iterateSource (Track.step c) w (m+n)=
      iterateSource (Track.step c) (iterateSource (Track.step c) w m) n := by
  induction m generalizing w with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,iterateSource];exact ih _

theorem prepend (h : Path c x y) (safe : Safe c y) :
    Safe c x ∧ (Halts (Track.step c) (·=[]) x ↔ Halts (Track.step c) (·=[]) y) := by
  obtain ⟨t,_,r,v⟩ := h.duration
  have later (k : Nat) (a : t≤k) : iterateSource (Track.step c) x k =
      iterateSource (Track.step c) y (k-t) := by
    conv => lhs;rw [show k=t+(k-t) by omega,follow,r]
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases a : k<t
    · exact fun _ => v k a
    rw [later k (by omega)]
    exact safe _
  · rintro ⟨k,u⟩
    by_cases a : k<t
    · exact False.elim ((v k a).1 u)
    exact ⟨k-t,(later k (by omega)).symm.trans u⟩
  rintro ⟨k,u⟩
  exact ⟨t+k,by rw [follow,r];exact u⟩

theorem drain (c : Controller α) (n : Nat) : iterateSource (Track.step c) [] n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem transfer {S : Type} (f : S → S) (z : S → Prop) (c : Controller α)
    (R : S → List α → Prop)
    (halt : ∀s w,R s w → z s → Move c w [])
    (next : ∀s w,R s w → ¬z s → ∃v,R (f s) v ∧ Path c w v)
    (s : S) (w : List α) (h : R s w) :
    Safe c w ∧ (Halts (Track.step c) (·=[]) w ↔ Halts f z s) := by
  have check (t : Nat) (s : S) (w : List α) (h : R s w) :
      let v := iterateSource (Track.step c) w t
      (v≠[] → Ready c v) ∧ (v=[] → Halts f z s) := by
    dsimp only
    induction t using Nat.strongRecOn generalizing s w with
    | ind t ih =>
      by_cases a : z s
      · have d := halt s w h a
        refine ⟨?_,fun _ => ⟨0,a⟩⟩
        cases t with
        | zero => exact fun _ => d.ready
        | succ t => rw [iterateSource,d.step,drain];exact fun l => False.elim (l rfl)
      obtain ⟨v,g,k⟩ := next s w h a
      obtain ⟨d,_,r,u⟩ := k.duration
      by_cases b : t<d
      · exact ⟨fun _ => u _ b,fun e => False.elim ((u _ b).1 e)⟩
      have e := ih (t-d) (by omega) _ _ g
      rw [show t=d+(t-d) by omega,follow,r]
      refine ⟨e.1,fun l => ?_⟩
      obtain ⟨n,a⟩ := e.2 l
      exact ⟨n+1,a⟩
  refine ⟨fun t => (check t s w h).1,?_,?_⟩
  · rintro ⟨t,d⟩
    exact (check t _ _ h).2 d
  rintro ⟨n,d⟩
  induction n generalizing s w with
  | zero => exact ⟨1,(halt s w h d).step⟩
  | succ n ih =>
    by_cases a : z s
    · exact ⟨1,(halt s w h a).step⟩
    obtain ⟨v,g,k⟩ := next s w h a
    obtain ⟨m,_,r,_⟩ := k.duration
    obtain ⟨t,e⟩ := ih _ _ g d
    exact ⟨m+t,by rw [follow,r];exact e⟩

end Rule30.DoubleRelay.Bobbin.Script.Deck
