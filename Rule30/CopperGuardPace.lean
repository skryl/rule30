import Rule30.CopperGuardBeat

/-!
Two cursors advance together. The scout moves one strobe per
iteration, the other moves at a fixed rate. The scout counts
successive physical returns, with no time resets.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open CTS (Program)
open Queue.Echo (Trace Launch)

inductive Pace (b s z : Nat) : Nat → Nat → Prop where
  | here : Pace b s z s z
  | more {t v} : Pace b s z t v → Pace b s z (t+b) (v+1)

def Cycles (L : Trace) (e b s z : Nat) : Nat → Nat → Nat → Prop
  | 0,t,v => t=s ∧ v=z
  | n+1,t,v => ∃ a u, Cycles L e b s z n a u ∧ Beat L e u v ∧ Pace b a u t v

variable {L : Trace} {e z s t u v w x k n b : Nat} {p : Program}

theorem pace (b s z n : Nat) : Pace b s z (s+b*n) (z+n) := by
  induction n with
  | zero => simp;exact .here
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc];exact .more ih

theorem Pace.exact (h : Pace b s z t v) : s+b*(v-z)=t ∧ z≤v := by
  induction h with
  | here => simp
  | @more a u _ ih =>
    rw [show u+1-z=u-z+1 by omega,Nat.mul_succ,←Nat.add_assoc,ih.1]
    omega

theorem Cycles.unique (h : Cycles L e b s z n t u) (g : Cycles L e b s z n v w) :
    t=v ∧ u=w := by
  induction n generalizing t u v w with
  | zero => rw [Cycles] at h g;omega
  | succ n ih =>
    obtain ⟨a,i,f,c,d⟩ := h
    obtain ⟨a',i',f',c',d'⟩ := g
    obtain ⟨rfl,rfl⟩ := ih f f'
    obtain rfl := c.unique c'
    exact ⟨d.exact.1.symm.trans d'.exact.1,rfl⟩

theorem cycles (h : Launch p L e k []) (a s b n : Nat) :
    Cycles L e b s (line e k a) n (s+(b*n)*2^k) (line e k (a+n)) := by
  induction n with
  | zero => simp [Cycles]
  | succ n ih =>
    refine ⟨_,_,ih,beat h (a+n),?_⟩
    rw [Nat.mul_succ,Nat.add_mul,←Nat.add_assoc,Nat.add_succ,line,line,
      Nat.succ_mul,←Nat.add_assoc]
    exact pace ..

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
