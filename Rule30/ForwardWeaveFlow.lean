import Rule30.ForwardWeaveCell

/-!
The live stream is present on every enabled site past the final boot
relay, on each selected emission. There is one payload and no ambiguity,
even when a pulse crosses several relays in a row.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

open ForwardWave (first enabled)
variable {p : Program} {w : Word} {q : Config p} {r v : Port p w}
  {i n s l : Nat} {x y : Digit}

/-- A pulse carries the incoming trit unchanged from the site just after
the previous relay to the current one. If it continues, the outgoing trit
is the output of a single state transition on the receiving ray. -/
inductive Flow : Nat → Port p w → Nat → Nat → Digit → Prop
  | wire {l r n i} : l<i → i≤station p r.post.rank →
      Flow l r (r.post.time n) i (r.input n)
  | pass {l r v s i x} : r.Pass v → Flow (station p r.post.rank) v s i x →
      Flow l r s i x

theorem Flow.east (g : r.Represents q) (u : l<station p r.post.rank) (f : Flow l r s i x) :
    l<i := by
  induction f generalizing q with
  | wire e _ => exact e
  | pass h _ ih =>
    exact Nat.lt_trans u (ih (g.step h) (ForwardWave.deeper p h.data.deeper))

theorem Flow.unique (g : r.Represents q) (f : Flow l r s i x) (a : Flow l r s i y) :
    x=y := by
  induction f generalizing q with
  | @wire l r n i _ m =>
    generalize e : r.post.time n=t at a
    cases a with
    | @wire _ _ k _ _ _ =>
      congr 1
      exact r.post.together (by assumption)
    | pass h b =>
      have := b.east (g.step h) (ForwardWave.deeper p h.data.deeper)
      omega
  | pass h b ih =>
    cases a with
    | wire _ e =>
      have := b.east (g.step h) (ForwardWave.deeper p h.data.deeper)
      omega
    | pass h' b =>
      obtain rfl := h.unique h'
      exact ih (g.step h) b

theorem Flow.active (g : r.Represents q) (u : first p≤l) (f : Flow l r s i x) :
    0<s ∧ 2^r.post.rank ∣ launch 0 w+s ∧ enabled (flags p w s) (first p) i=true := by
  induction f generalizing q with
  | @wire l r n i a e =>
    have z := r.post.reached n
    exact ⟨r.post.present n,ForwardWave.arrives.mp z,reached z (by omega) e⟩
  | pass h _ ih =>
    obtain ⟨d,e,f⟩ := ih (g.step h) (ForwardWave.reaches p _)
    exact ⟨d,Nat.dvd_trans (ForwardWave.division h.data.deeper).1 e,f⟩

theorem enabled_above (h : 2^n ∣ launch 0 w+s)
    (a : station p n<i) (e : enabled (flags p w s) (first p) i=true) :
    2^(n+1) ∣ launch 0 w+s := by
  obtain ⟨j,z⟩ := ForwardWave.level w s
  have u := (ForwardWave.atMost z).mp h
  have v := (ForwardWave.enabled_iff ..).mp e
  have m := ((ForwardWave.collision z).bound (ForwardWave.reaches p j)).mp v.2
  apply (ForwardWave.atMost z).mpr
  by_cases y : n=j
  · rw [y] at a;omega
  omega

theorem available (g : r.Represents q) (l0 : l<station p r.post.rank) (a : l<i) (h : 2^r.post.rank ∣ launch 0 w+s)
    (e : enabled (flags p w s) (first p) i=true) : ∃ x, Flow l r s i x := by
  induction z : i-l using Nat.strongRecOn generalizing l r q with
  | ind m ih =>
    by_cases b : i≤station p r.post.rank
    · have h' : arrive p w r.post.rank s := ForwardWave.arrives.mpr h
      have t : r.post.time 0≤s := by
        by_cases y : s<r.post.time 0
        · exact False.elim (g.pure.fresh y h')
        omega
      obtain ⟨n,t'⟩ := r.post.full t h'
      rw [←t']
      exact ⟨_,.wire (n:=n) a b⟩
    obtain ⟨v,y⟩ := g.sends
    have k := (g.address y).1
    have d : 2^v.post.rank ∣ launch 0 w+s := by
      rw [k]
      exact enabled_above h (by omega : station p r.post.rank<i) e
    obtain ⟨x,t⟩ := ih _ (by omega : i-station p r.post.rank<m)
      (g.step y) (ForwardWave.deeper p y.data.deeper) (by omega) d rfl
    exact ⟨x,.pass y t⟩

theorem coverage (g : r.Represents q) (u : first p≤l) (a : l<station p r.post.rank) :
    (∃ x, Flow l r s i x) ↔ 0<s ∧ 2^r.post.rank ∣ launch 0 w+s ∧
      l<i ∧ enabled (flags p w s) (first p) i=true := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,z,b⟩ := h.active g u
    exact ⟨y,z,h.east g a,b⟩
  rintro ⟨y,z,m,b⟩
  exact available g a m z b

end Rule30.ForwardWeave
