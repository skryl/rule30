import Rule30.PentaTollSwiftBootSparsePool

/-! With a known least budget, filter the candidates by each finite
test and ask whether their oracle answers agree. Every reported
answer is sound. Once all bad members of a fixed pool have failed,
an answer is returned at every later horizon. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

abbrev Probe := List Nat → Nat → Bool
abbrev Oracle := List Nat → Bool

def reject (a : Probe) (r b n : Nat) :=
  (List.range b).all fun j=>(pool r j).all fun s=>!(a s n)

def agrees (a : Probe) (o : Oracle) (r b n : Nat) (v : Bool) :=
  (pool r b).all fun s=> !(a s n) || o s==v

def query (a : Probe) (o : Oracle) (r b n : Nat) : Option Bool :=
  if reject a r b n then
    if agrees a o r b n true then some true
    else if agrees a o r b n false then some false else none
  else none

structure Search (P : Test) (r : Nat → Nat) (a : Probe) (b : Nat) : Prop where
  scope : Scope P r
  down : Down P
  correct : ∀s n,a s n=true ↔ P s n
  enough : ∀n,Finite P r b n
  least : ∀j,j<b → ¬(∀n,Finite P r j n)

variable {P : Test} {r : Nat → Nat} {a : Probe} {b n : Nat}

theorem Search.reject_iff (h : Search P r a b) (n : Nat) :
    reject a (r n) b n=true ↔ Lower P r b n := by
  simp only [reject,List.all_eq_true,List.mem_range,member,Bool.not_eq_true']
  constructor
  · rintro t j l ⟨s,u,v,p⟩
    exact Bool.false_ne_true ((t j l s ⟨u,v⟩).symm.trans ((h.correct s n).mpr p))
  intro t j l s u
  apply Bool.eq_false_iff.mpr
  exact fun g=>t j l ⟨s,u.1,u.2,(h.correct s n).mp g⟩

theorem Search.agrees_iff (h : Search P r a b) (o : Oracle) (n : Nat) (v : Bool) :
    agrees a o (r n) b n v=true ↔
      ∀s,s∈pool (r n) b → P s n → o s=v := by
  rw [agrees,List.all_eq_true]
  constructor
  · intro g s t p
    have f := g s t
    simpa [(h.correct s n).mpr p] using f
  intro g s l
  cases t : a s n with
  | false => rfl
  | true => simp [g s l ((h.correct s n).mp t)]

theorem Search.sound (h : Search P r a b) (o : Oracle) {v : Bool}
    (z : query a o (r n) b n=some v) :
    ∃s : List Nat,s.length≤b ∧ (∀j,P s j) ∧ o s=v := by
  rw [query] at z
  split at z
  · rename_i l
    obtain ⟨s,u,g⟩ := h.scope.survivor h.down ((h.reject_iff n).mp l) h.enough
    refine ⟨s,((member _ _ _).mp u).1,g,?_⟩
    split at z
    · rename_i t
      exact ((h.agrees_iff o n true).mp t s u (g n)).trans (Option.some.inj z)
    split at z
    · rename_i t
      exact ((h.agrees_iff o n false).mp t s u (g n)).trans (Option.some.inj z)
    contradiction
  contradiction

theorem Search.settles (h : Search P r a b) (o : Oracle) (v : Bool)
    (e : ∀s : List Nat,s.length≤b → (∀j,P s j) → o s=v) :
    ∃k,∀n,k≤n → query a o (r n) b n=some v := by
  obtain ⟨k,t⟩ := h.scope.minimum h.down b h.least
  obtain ⟨m,g⟩ := stable h.down (pool (r k) b)
  refine ⟨max k m,?_⟩
  intro n l
  have good : Lower P r b n := fun j u=>h.scope.reject h.down (by omega) (t _ u)
  have same : agrees a o (r n) b n v=true := by
    apply (h.agrees_iff _ _ _).mpr
    intro s u f
    have w := ((member _ _ _).mp u).1
    have y := (h.scope.lock t s w (h.down s k n (by omega) f)).2
    exact e s w (g s y (h.down s m n (by omega) f))
  cases v with
  | true => rw [query,if_pos ((h.reject_iff n).mpr good),if_pos same]
  | false =>
    have z : ¬agrees a o (r n) b n true=true := by
      intro bad
      obtain ⟨s,u,w⟩ := h.scope.survivor h.down good h.enough
      exact Bool.false_ne_true (((h.agrees_iff o n false).mp same s u (w n)).symm.trans
        ((h.agrees_iff o n true).mp bad s u (w n)))
    rw [query,if_pos ((h.reject_iff n).mpr good),if_neg z,if_pos same]

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
