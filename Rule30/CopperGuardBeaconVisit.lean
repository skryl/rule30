import Rule30.CopperGuardBeaconMove

/-!
The mounted orbit starts with a fixed prelude. Then follow
the unique retimed Move on physical rows. The visit predicate
does not mention the source trajectory. All compiled commands
including the dispatch and padding have their literal heads.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live)
open GuardSentinel (socket input film real)

variable (p : Program) (w : Word)

def board := GuardSentinel.carrier p w
def start := bias (board p w) 0+(board p w).E
def date := instant (board p w) (socket p w).prog (input p w)
def edge (u d : Nat) :=
  Move (board p w) (Queue.Fast.shape (socket p w).prog) (film p w u) d

inductive Visit : Nat → Nat → Prop where
  | start : Visit 0 (GuardBeacon.start p w)
  | step {k u d : Nat} : Visit k u → edge p w u d → Visit (k+1) (u+d)

theorem edgeIff (k : Nat) (e : live (socket p w).prog (input p w) k) :
    (∃ d, edge p w (date p w k) d) ↔
      ¬CTS.halted (state (socket p w).prog (input p w) k) := by
  unfold edge
  rw [real]
  exact enabled (board p w) ((socket p w).loaded _) rfl e

theorem edgeTime (k : Nat) (e : live (socket p w).prog (input p w) (k+1)) :
    ∃ d, 0<d ∧ (∀ t, edge p w (date p w k) t ↔ t=d) ∧
      date p w k+d=date p w (k+1) := by
  unfold edge
  rw [real]
  exact advance (board p w) ((socket p w).loaded _) rfl e

theorem trace (k : Nat) (e : live (socket p w).prog (input p w) k) :
    Visit p w k (date p w k) := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    obtain ⟨d,_,m,t⟩ := edgeTime p w k e
    rw [←t]
    exact .step (ih (fun j a => e j (by omega))) ((m d).mpr rfl)

theorem authentic {k u : Nat} (a : Visit p w k u) :
    live (socket p w).prog (input p w) k ∧ u=date p w k := by
  induction a with
  | start => exact ⟨by intro i l;omega,rfl⟩
  | @step j u d v m ih =>
    obtain ⟨g,rfl⟩ := ih
    have l : live (socket p w).prog (input p w) (j+1) := by
      intro i h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|b
      · exact (edgeIff p w _ g).mp ⟨d,m⟩
      exact g i b
    obtain ⟨t,_,r,s⟩ := edgeTime p w j l
    rw [(r d).mp m]
    exact ⟨l,s⟩

theorem physical {k u : Nat} (a : Visit p w k u) :
    let s := state (socket p w).prog (input p w) k
    let c := board p w
    (∀ j v, parse c (socket p w).width (film p w u) j v=true ↔ k=j ∧ v=s.tape) ∧
      film p w u (c.tap (k+1))=s.tape.headD true ∧ anchor c k<u := by
  obtain ⟨e,rfl⟩ := authentic p w a
  have z := (Queue.Binary.reaches (c:=board p w) rfl e).2.2
  dsimp only
  rw [real]
  exact ⟨parsed _ z,rawHead ..,ahead ..⟩

theorem allCommands {k u : Nat} (a : Visit p w k u) :
    let s := state (socket p w).prog (input p w) k
    let c := board p w
    parse c (socket p w).width (film p w u) k s.tape=true ∧
    film p w u (c.tap (k+1))=s.tape.headD true ∧
    ((∃ d,edge p w u d) ↔ ¬CTS.halted s) ∧
    ∀ d,edge p w u d → 0<d ∧ Visit p w (k+1) (u+d) := by
  obtain ⟨h,r⟩ := authentic p w a
  obtain ⟨g,b,_⟩ := physical p w a
  refine ⟨(g _ _).mpr ⟨rfl,rfl⟩,b,by rw [r];exact edgeIff p w k h,?_⟩
  intro d e
  have v := Visit.step a e
  have l := (authentic p w v).1
  obtain ⟨t,f,m,_⟩ := edgeTime p w _ l
  rw [r] at e
  exact ⟨(m d).mp e |>.symm ▸ f,v⟩

end Rule30.Copper.GuardBeacon
