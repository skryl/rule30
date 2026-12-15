import Rule30.CopperGuardCycle

/-!
Every four pops perform one source command until the first mark.
The control occurs at an arbitrary offset in a tape exactly when
that first mark has completed its writing pop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open CTS (initial next)
open Siren (Cell Tape plain write after add safe signal First preserved)

variable (p : Target)

theorem permanent (j : Nat) (u : Tape) (h : none∈u) (t : Nat) :
    Has (after (packet p j u) t).tape none := by
  induction t using Nat.strongRecOn generalizing j u with
  | ind t ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      by_cases k : t<4
      · exact (midway p j u a t k).mpr h
      rw [show t=4+(t-4) by omega,add,cycle]
      exact ih _ (by omega) _ _ (preserved p j h)

theorem regular (j : Nat) (b : Bool) (w : Word) (g : ¬p.marked (state p j (b::w))) :
    after (packet p j (plain (b::w))) 4=
      packet p (j+1) (plain (w++Bell.emit p j b)) := by
  change after (packet p j (some b::plain w)) 4=_
  rw [cycle,write,safe g,plain,plain,plain,List.map_append]

theorem existsBefore (j : Nat) (w : Word) (t : Nat) :
    Has (after (packet p j (plain w)) t).tape none ↔
      ∃ i, 4*i+4≤t ∧ p.marked (after (state p j w) i) := by
  induction t using Nat.strongRecOn generalizing j w with
  | ind t ih =>
    cases w with
    | nil =>
      have g : ∀ i, after (state p j []) i=state p j [] := Seal.frozen _ _
      have f : after (packet p j (plain [])) t=state (target p) (4*j) [] :=
        Seal.frozen ..
      simp only [f,g]
      simp [Has,sees,letter,flag,Plan.Target.marked,state]
    | cons b w =>
      by_cases d : t<4
      · refine iff_of_false ?_ ?_
        · exact fun h => by
            have f := (midway p j (plain w) (some b) t d).mp h
            simp [plain] at f
        rintro ⟨i,k,_⟩;omega
      rw [show t=4+(t-4) by omega,add]
      by_cases g : p.marked (state p j (b::w))
      · refine iff_of_true ?_ ⟨0,by omega,g⟩
        change Has (after (after (packet p j (some b::plain w)) 4) _).tape none
        rw [cycle,write,signal g]
        exact permanent _ _ _ (by simp) _
      rw [regular _ _ _ _ g,ih _ (by omega)]
      constructor
      · rintro ⟨i,k,f⟩
        refine ⟨i+1,by omega,?_⟩
        rw [after,iterateSource,consume];exact f
      rintro ⟨i,k,f⟩
      cases i with
      | zero => exact False.elim (g f)
      | succ i =>
        rw [after,iterateSource,consume] at f
        exact ⟨i,by omega,f⟩

def start (w : Word) := initial (target p).prog (encode w)

theorem source (w : Word) : start p w=packet p 0 (plain w) := Seal.begin _ _

theorem onset (w : Word) (t : Nat) :
    Has (after (start p w) t).tape none ↔
      ∃ i, 4*i+4≤t ∧ p.marked (after (initial p.prog w) i) := by
  rw [source,existsBefore,Seal.begin]

theorem detects (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, Has (after (start p w) t).tape none := by
  constructor
  · rintro ⟨i,g⟩
    exact ⟨4*i+4,(onset ..).mpr ⟨i,by omega,g⟩⟩
  rintro ⟨t,g⟩
  obtain ⟨i,_,k⟩ := (onset ..).mp g
  exact ⟨i,k⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
