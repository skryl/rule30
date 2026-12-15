import Rule30.CompassBellCrestFoldWire

/-!
An actual tied record presents the next test after exactly 41069
ticks. Opposite directions of disagreement have distinct onset
times in the same source-command interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open HiddenTile
open Difference (detector firstAt)

def job (p : Bool×Bool) := Restart.two p.1 (!p.2) 1
def jobs (u : Letters) := u.map job++[job idle]
def Holds (u : Letters) (x : Row) := Restart.State (jobs u) x
def delay (b : Bool) := if b then 24020 else 22644
def whenAt (k : Nat) (b : Bool) := 41069*k+delay b

variable {x : Row} {u v : Letters} {p : Bool×Bool} {b : Bool} {k : Nat}

theorem radius (u : Letters) : Restart.width (jobs u)=3771 := by
  cases u <;> rfl

theorem handoff (g : Holds (p::u) x) (e : p.1=p.2) :
    Holds u (run x 41069) ∧ ∀ t<41069, ¬detector.fires (run x t) := by
  change Restart.State (job p::jobs u) x at g
  have l : (job p).word.count true=(job p).threshold := by
    obtain ⟨a,b⟩ := p
    change a=b at e
    subst a;cases b <;> decide
  have s : Difference.stop (job p).threshold (job p).word.length+
      Restart.gap (Restart.width (jobs u))=41069 := by
    rw [radius];change Difference.stop 1 3+Restart.gap 3771=41069;decide
  rw [←s]
  exact ⟨(Restart.prepared g).restart l,(Restart.prepared g).wait l (Restart.safe _)⟩

theorem crossed (g : Holds (u++v) x) (e : Flat u) :
    Holds v (run x (41069*u.length)) ∧
      ∀t<41069*u.length,¬detector.fires (run x t) := by
  induction u generalizing x with
  | nil => exact ⟨g,fun _ l => by simp at l⟩
  | cons a u ih =>
    rw [List.cons_append] at g
    obtain ⟨q,z⟩ := handoff g (e _ (by simp))
    obtain ⟨f,c⟩ := ih q (fun a l => e a (by simp [l]))
    rw [List.length_cons,show 41069*(u.length+1)=41069+41069*u.length by omega,run_add]
    refine ⟨f,?_⟩
    intro t l
    by_cases d : t<41069
    · exact z t d
    rw [show t=41069+(t-41069) by omega,run_add]
    exact c _ (by omega)

theorem pulse (g : Holds ((b,!b)::u) x) : firstAt x (delay b) := by
  change Restart.State (job (b,!b)::jobs u) x at g
  rw [Restart.reading _ g,Restart.timeOf,Restart.report]
  cases b
  · exact Or.inl ⟨by decide,rfl⟩
  exact Or.inr (Or.inl ⟨by decide,rfl⟩)

theorem physical (g : Holds u x) (e : Event u k b) : firstAt x (whenAt k b) := by
  obtain ⟨v,w,rfl,c,rfl⟩ := e
  obtain ⟨q,z⟩ := crossed g c
  exact (Restart.resumeTime z).mpr ⟨_,rfl,pulse q⟩

theorem quiet (g : Holds u x) (e : Flat u) : ¬detector.eventually x := by
  rw [Restart.answer _ g]
  rintro ⟨a,l,h⟩
  have d (p : Bool×Bool) (q : p.1=p.2) : ¬(job p).mismatch := by
    obtain ⟨b,c⟩ := p
    change b=c at q
    subst b;cases c <;> unfold Restart.Job.mismatch <;> decide
  rw [jobs,List.mem_append] at l
  rcases l with z|z
  · obtain ⟨p,v,rfl⟩ := List.mem_map.mp z;exact d _ (e p v) h
  rw [List.mem_singleton] at z
  rw [z] at h
  exact d _ rfl h

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
