import Rule30.CompassSirenCycle

/-!
At every single compiled pop, an adjacent pair of ones is
present exactly when there was an earlier marked source read.
This includes all partially consumed packets and the empty tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open CTS (next initial)

variable (p : Target)

theorem preserved (j : Nat) {a : Cell} {u : Tape} (h : none∈a::u) :
    none∈u++write p j a := by
  cases a with
  | none => simp [write]
  | some b =>
    have e : none∈u := by simpa using h
    simp [e]

theorem permanent (j : Nat) (u : Tape) (h : none∈u) (t : Nat) :
    Burst (after (packet p j u) t).tape := by
  induction t using Nat.strongRecOn generalizing j u with
  | ind t ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      by_cases d : t=0
      · subst t;exact (occurs _).mpr h
      by_cases k : t<4
      · exact (midway p j u a t (by omega) k).mpr (preserved p j h)
      rw [show t=4+(t-4) by omega,add,cycle]
      exact ih _ (by omega) _ _ (preserved p j h)

theorem localRead (j : Nat) (b : Bool) (w : Word) (t : Nat)
    (a : 0<t) (h : t<4) :
    Burst (after (packet p j (plain (b::w))) t).tape ↔
    p.marked (state p j (b::w)) := by
  change Burst (after (packet p j (some b::plain w)) t).tape ↔ _
  rw [midway _ _ _ _ _ a h,List.mem_append,write,replace p j b w]
  have e : none∉plain w := by simp [plain]
  simp [e]

theorem regular (j : Nat) (b : Bool) (w : Word) (g : ¬p.marked (state p j (b::w))) :
    after (packet p j (plain (b::w))) 4=
    packet p (j+1) (plain (w++Bell.emit p j b)) := by
  change after (packet p j (some b::plain w)) 4=_
  rw [cycle,write,safe g,plain,plain,plain,List.map_append]

theorem existsBefore (j : Nat) (w : Word) (t : Nat) :
    Burst (after (packet p j (plain w)) t).tape ↔
      ∃ i, 4*i<t ∧ p.marked (after (state p j w) i) := by
  induction t using Nat.strongRecOn generalizing j w with
  | ind t ih =>
    cases w with
    | nil =>
      have g : ∀ i, after (state p j []) i=state p j [] := Seal.frozen _ _
      have f : after (packet p j (plain [])) t=state (target p) (4*j) [] :=
        Seal.frozen .. 
      simp only [f,g]
      simp [Plan.Target.marked,state,nil]
    | cons b w =>
      by_cases z : t=0
      · subst t
        exact iff_of_false (clear _) (by simp)
      by_cases d : t<4
      · rw [localRead _ _ _ _ _ (by omega) d]
        refine ⟨fun h => ⟨0,by omega,h⟩,?_⟩
        rintro ⟨i,k,h⟩
        have : i=0 := by omega
        subst i;exact h
      rw [show t=4+(t-4) by omega,add]
      by_cases g : p.marked (state p j (b::w))
      · refine iff_of_true ?_ ⟨0,by omega,g⟩
        change Burst (after (after (packet p j (some b::plain w)) 4) _).tape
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
    alarm (after (start p w) t).tape=true ↔
      ∃ i, 4*i<t ∧ p.marked (after (initial p.prog w) i) := by
  rw [test,source,existsBefore,Seal.begin]

theorem detects (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, alarm (after (start p w) t).tape=true := by
  constructor
  · rintro ⟨i,g⟩
    exact ⟨4*i+1,(onset ..).mpr ⟨i,by omega,g⟩⟩
  rintro ⟨t,g⟩
  obtain ⟨i,_,k⟩ := (onset ..).mp g
  exact ⟨i,k⟩

end Rule30.Rotor.Front.Pair.Compass.Siren
