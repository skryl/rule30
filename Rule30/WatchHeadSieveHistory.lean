import Rule30.WatchHeadSieveRestore

/-! The receiver handles any sequence of ordinary misses and two-contact
returns. A single local test at a later round can then force a report
or rule one out forever, independently of all data above the key. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve

def continues (z : Nat) := !gate z || upper z 16%32==17
def advance (z : Nat) := if gate z then restoredWord z else update z
def prior (z n : Nat) := ∀ j<n, continues (iterateSource advance z j)=true

theorem round {z : Nat} (a : allowed z) (h : continues z=true) :
    allowed (advance z) ∧ run (station z) 20=station (advance z) ∧
    (∀ t<20, ¬guarded.fires (run (station z) t)) ∧
    ∀ t<20, raw.fires (run (station z) t) ↔ gate z=true ∧ (t=16 ∨ t=18) := by
  cases g : gate z
  · rw [advance,if_neg (by rw [g];decide)]
    obtain ⟨b,e,d⟩ := renew a g
    exact ⟨b,e,fun _ l f => d _ l (refines f),
      fun _ l => iff_of_false (d _ l) (fun p => Bool.false_ne_true p.1)⟩
  have v : upper z 16%32=17 := by simpa [continues,g] using h
  rw [advance,if_pos g]
  obtain ⟨b,e,d,p⟩ := restore a g v
  exact ⟨b,e,d,fun _ l => (p _ l).trans (and_iff_right rfl).symm⟩

theorem history {z n : Nat} (a : allowed z) (h : prior z n) :
    allowed (iterateSource advance z n) ∧
    run (station z) (20*n)=station (iterateSource advance z n) ∧
    ∀ t<20*n, ¬guarded.fires (run (station z) t) := by
  induction n generalizing z with
  | zero => exact ⟨a,rfl,fun _ l => by omega⟩
  | succ n ih =>
    obtain ⟨b,e,d,_⟩ := round a (h 0 (by omega))
    obtain ⟨v,p,q⟩ := ih b (fun j l => h (j+1) (by omega))
    rw [Nat.mul_succ,Nat.add_comm (20*n)]
    refine ⟨v,by rw [run_add,e];exact p,?_⟩
    intro t l
    by_cases k : t<20
    · exact d _ k
    rw [show t=20+(t-20) by omega,run_add,e]
    exact q _ (by omega)

theorem forever {z : Nat} (a : allowed z)
    (h : ∀ j, continues (iterateSource advance z j)=true) :
    ¬guarded.eventually (station z) := by
  rintro ⟨t,f⟩
  exact (history (n:=t+1) a (fun j _ => h j)).2.2 _ (by omega) f

theorem rawAt {z n : Nat} (a : allowed z) (h : prior z n) (i : Nat) (l : i<n)
    (t : Nat) (p : t<20) :
    raw.fires (run (station z) (20*i+t)) ↔ gate (iterateSource advance z i)=true ∧
      (t=16 ∨ t=18) := by
  obtain ⟨b,e,_⟩ := history (n:=i) a (fun j v => h j (by omega))
  rw [run_add,e]
  exact (round b (h i l)).2.2.2 t p

def expose (z : Nat) := whole z 4
def panel (x : Nat) := Watched.Control.build (Watched.Control.ground 4) x

theorem exposed {z n : Nat} (a : allowed z) (h : prior z n) :
    run (station z) (20*n+4)=panel (expose (iterateSource advance z n)) ∧
    ∀ t<20*n+4, ¬guarded.fires (run (station z) t) := by
  obtain ⟨b,e,q⟩ := history a h
  constructor
  · rw [run_add,e]
    exact (stage b (t:=4) (by decide) (.inl (by decide))).2.2
  intro t l
  by_cases k : t<20*n
  · exact q _ k
  rw [show t=20*n+(t-20*n) by omega,run_add,e]
  exact fun f => absent b (by omega) (.inl (by omega)) (refines f)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
