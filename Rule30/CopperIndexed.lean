import Rule30.CopperScheduled

/-! A fixed finite command number on a live cyclic tag run. The
lower carrier is chosen for this specific future contact, using
the command's age. No execution bound for a general halt is known. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Repetition
open Pulse (Word)
open CTS (Program Config next initial)
open Siren (after)

def Steps (s : Queue.Splice) (p : Program) : Nat → Nat → Row → Row → Prop
  | 0,a,x,y => a=0 ∧ x=y
  | m+1,a,x,y => ∃ d k, s.Move p.size (Queue.data p).length x d ∧
      a=d+k ∧ Steps s p m k (s.q.after x d) y

variable {p : Program}

theorem route {c : Config p} {j m : Nat}
    (g : c.phase=Queue.phase p j) (l : (after c m).tape≠[]) :
    ∃ a, Queue.launch j c.tape+a=Queue.launch (j+3*m) (after c m).tape ∧
      ∀ s : Queue.Splice, s.Enabled p →
      Steps s p m a (s.deck j c.tape) (s.deck (j+3*m) (after c m).tape) := by
  induction m generalizing c j with
  | zero => exact ⟨0,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | succ m ih =>
    obtain ⟨i,w⟩ := c
    dsimp only at g
    subst i
    cases w with
    | nil =>
      rw [Siren.freeze rfl] at l
      exact False.elim (l rfl)
    | cons b w =>
      let c : Config p := ⟨Queue.phase p j,b::w⟩
      have u : (next c).phase=Queue.phase p (j+3) := Fin.ext (Queue.rotation p j)
      have e : (next c).tape=w++Queue.production p j b := by
        cases b <;> simp [c,next,Queue.production]
      obtain ⟨a,z,r⟩ := ih u l
      rw [e] at z r
      rw [show j+3*(m+1)=j+3+3*m by omega]
      refine ⟨Queue.cost p j b w+a,?_,fun s h =>
        ⟨_,a,(s.move h j b w _).mpr rfl,rfl,?_⟩⟩
      · rw [←Nat.add_assoc]
        exact (congrArg (·+a) (Queue.crossed p j b w).2).trans z
      change Steps _ _ _ _ (s.q.after (s.deck j (b::w)) _) _
      rw [s.result]
      exact r s h

variable (v : Word) (m : Nat) (b : Bool) (u : Word)

theorem indexed (e : (after (initial p v) m).tape=b::u) :
    let j := 3*m
    let s := device p j b u
    let x := s.deck 0 v
    ∃ a, Steps s p m a x (installed p j b u) ∧
      s.q.after x a=installed p j b u ∧
      ∀ n, lead p j a<n →
        (Failed (run x) (sensor p j (lead p j a) n) ↔ b=true) := by
  have w : (initial p v).phase=Queue.phase p 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  obtain ⟨a,z,f⟩ := route w (m:=m) (by rw [e];simp)
  rw [e,Nat.zero_add] at z f
  obtain ⟨h,g,c⟩ := appointment p (3*m) b u v a z
  refine ⟨a,f _ ⟨rfl,rfl⟩,h,fun n hn => ?_⟩
  exact (inTime g (clean g.1 hn)).trans (by rw [c];simp)

end Rule30.Copper
