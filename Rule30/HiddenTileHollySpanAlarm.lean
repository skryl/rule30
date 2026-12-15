import Rule30.HiddenTileHollySpanControl

/-! During older blocks, zero is a valid representation of pending
data. A second fixed observation three turns later distinguishes
exhaustion from every such temporary zero, at all start times. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word)

def alarm (x : Row) (t : Nat) := found x t ∧ found x (t+208611)
def panel (x : Row) (t : Nat) := detector.fires (run x t) ∧ detector.fires (run x (t+208611))

variable {x : Row} {a b c : Bool} {ds : Word} {k : Nat}

theorem unmasked (a b c : Bool) (ds : Word) (k : Nat) (l : drain ds≤k) :
    reg a b c ds k=4 ↔ source a b c ds k=[] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [after,empty]

theorem never (u v w : Op) (e : next w (next v (next u 4))=4) :
    u 4=false ∧ v 4=false ∧ w 4=false := by
  have h : ∀a b c : Bool,Hub.shift (Hub.shift (Hub.shift 4 a) b) c=4 →
      a=false ∧ b=false ∧ c=false := by decide
  obtain ⟨a,b,c⟩ := h (u 4) (v (next u 4)) (w (next v (next u 4))) e
  rw [next,a,show Hub.shift 4 false=4 by decide] at b
  rw [next,next,a,show Hub.shift 4 false=4 by decide,b] at c
  exact ⟨a,b,c⟩

theorem precludes (l : k<drain ds) (e : reg a b c ds k=4) :
    reg a b c ds (k+3)≠4 := by
  intro v
  rw [step,step,step,e] at v
  obtain ⟨s,t,u⟩ := never _ _ _ v
  have z (r : Nat) (l : r<drain ds) (q : r%3=2) : control ds r 4=true := by
    rw [control,if_pos l,mask,if_pos q];rfl
  unfold drain date at l
  rcases (show k%3=2 ∨ (k+1)%3=2 ∨ (k+2)%3=2 by omega) with h|h|h
  · rw [z _ (by unfold drain date;omega) h] at s;contradiction
  · rw [z _ (by unfold drain date;omega) h] at t;contradiction
  rw [z _ (by unfold drain date;omega) h] at u;contradiction

theorem matchPair (a b c : Bool) (ds : Word) (k : Nat) :
    reg a b c ds k=4 ∧ reg a b c ds (k+3)=4 ↔ source a b c ds k=[] := by
  by_cases l : k<drain ds
  · exact ⟨fun h => False.elim (precludes l h.1 h.2),
      fun h => False.elim (nonempty a b c ds l h)⟩
  rw [unmasked _ _ _ _ _ (by omega),unmasked _ _ _ _ _ (by omega)]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [source.step,source.step,source.step,h]
  rfl

theorem Loaded.test (g : Loaded x a b c ds) (t : Nat) :
    alarm x t ↔ ∃k,t=anchor k ∧ source a b c ds k=[] := by
  rw [alarm,Ready.vertical g,Ready.vertical g]
  constructor
  · rintro ⟨⟨k,rfl,w⟩,⟨j,u,h⟩⟩
    have e : j=k+3 := by unfold anchor period at u;omega
    subst j
    exact ⟨k,rfl,(matchPair _ _ _ _ _).mp ⟨w,h⟩⟩
  rintro ⟨k,rfl,e⟩
  obtain ⟨w,h⟩ := (matchPair _ _ _ _ _).mpr e
  exact ⟨⟨k,rfl,w⟩,⟨k+3,by unfold anchor period;omega,h⟩⟩

theorem Loaded.spatial (g : Loaded x a b c ds) (t : Nat) : panel x t ↔ alarm x t := by
  rw [panel,alarm,Ready.spatial g,Ready.spatial g,Ready.vertical g,Ready.vertical g]

theorem Loaded.halts (g : Loaded x a b c ds) :
    Halts CTS.next CTS.halted (CTS.initial rule (seed a b c ds)) ↔ ∃t,alarm x t := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,(g.test _).mpr ⟨k,rfl,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨k,_,q⟩ := (g.test t).mp h
  exact ⟨k,q⟩

end Rule30.HiddenTile.Holly.Home.Toggle.Span
