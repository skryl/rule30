import Rule30.WatchHeadGaugeCounter

/-! A first zero has a well-defined physical time. The nine-site
readout is dark at every preceding tick and on at that precise time,
including for arbitrarily long computation prefixes. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def First (x : Row) (t n : Nat) := Quiet x t n ∧ lit (frame x n) (t+n)

def Last (a : Program) (u : Job) (z : Int) (q : Bool) :=
  Valid a z q ∧ balance z q a=1 ∧ u.act (answer q a)=true

variable {x : Row} {j z : Int} {q : Bool} {t : Nat} {s : Tape}
  {u : Job} {a b : Program}

theorem valid_nil (l : 0<z) : Valid [] z q := by
  intro a b h
  obtain ⟨r,_⟩ := List.append_eq_nil_iff.mp h.symm
  rwa [r,balance_nil]

theorem Valid.cons (l : 0<z) (h : Valid a (update z (u.act q)) (u.act q)) :
    Valid (u::a) z q := by
  intro c d g
  cases c with
  | nil => rwa [balance_nil]
  | cons e c =>
    rw [List.cons_append,List.cons.injEq] at g
    rw [←g.1,balance_cons]
    exact h c d g.2

theorem Valid.append (h : Valid a z q) (k : Valid b (balance z q a) (answer q a)) :
    Valid (a++b) z q := by
  induction a generalizing z q with
  | nil => rwa [List.nil_append,←balance_nil z q,←show answer q []=q by rfl]
  | cons u a ih =>
    rw [List.cons_append]
    apply Valid.cons h.start
    rw [balance_cons,answer] at k
    exact ih h.rest k

theorem Last.cons (l : 0<z) {v : Job} (h : Last a u (update z (v.act q)) (v.act q)) :
    Last (v::a) u z q := by
  rw [Last,balance_cons,answer]
  exact ⟨Valid.cons l h.1,h.2⟩

theorem casesOf (us : Program) (q : Bool) (l : 0<z) :
    Valid us z q ∨ ∃ a u b,us=a++u::b ∧ Last a u z q := by
  induction us generalizing z q with
  | nil => exact Or.inl (valid_nil l)
  | cons u us ih =>
    by_cases p : 0<update z (u.act q)
    · rcases ih (u.act q) p with v | ⟨a,w,b,e,g⟩
      · exact Or.inl (v.cons l)
      exact Or.inr ⟨u::a,w,b,by rw [e,List.cons_append],g.cons l⟩
    refine Or.inr ⟨[],u,us,rfl,valid_nil l,?_⟩
    rw [balance_nil,answer]
    cases e : u.act q <;> rw [e] at p <;> simp [update] at p ⊢ <;> omega

theorem Last.empty (h : Last a u z q) (b : Program) : EmptyAt (a++u::b) z q := by
  refine ⟨a++[u],b,by simp,?_⟩
  rw [balance_append,balance_cons,balance_nil,h.2.1,h.2.2]
  rfl

theorem Valid.safe (h : Valid a z q) : ¬EmptyAt a z q := by
  rintro ⟨b,c,e,f⟩
  have := h b c e
  omega

theorem Last.first (r : Last a u z q) (h : Carries x j t q z (load (a++u::b) s)) :
    First x t (elapsed q a+668) := by
  rw [load_append] at h
  have d := r.1.quiet h
  have v := h.advance a
  rw [load,r.2.1] at v
  have y := v.next u
  have w := v.wait u (by decide)
  rw [r.2.2,show cost true=668 by rfl] at y w
  rw [show update 1 true=0 by rfl] at y
  rw [First,add,←Nat.add_assoc]
  exact ⟨quietJoin d w,y.marker⟩

theorem First.physical {n : Nat} (h : First x 0 n) :
    lamp x n ∧ ∀ k<n,¬lamp x k := by
  constructor
  · rw [←HeadGauge.physical]
    simpa only [Nat.zero_add] using h.2
  intro k l
  rw [←HeadGauge.physical]
  simpa only [Nat.zero_add] using h.1 k l

end Rule30.HeadGauge
