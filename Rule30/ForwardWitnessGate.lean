import Rule30.ForwardWitnessPath

/-!
The witness is at physical site zero exactly at short endpoints.
The statement includes every tick of the search, even when a
search begins immediately after such an endpoint.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk)
open ForwardRhythm (Hit Read width changed)
open ForwardBeat (clear raw)

variable {d n t : Nat} {x : Desk} {e : Hit} {m : Mode}

theorem shortTime (v : Read d x (width d n) e) (f : 0<e.short) :
    budget d e.short=shortLength d n := by
  have u := (timings v).2.2
  split at u
  · omega
  rw [u];rfl

theorem flag (v : Read d x (width d n) e) (m : Mode)
    (h : 0<t) (k : t≤finish d x e) :
    site (beacon d m x (width d n) e t)=0 ↔ t=finish d x e ∧ 0<e.short := by
  have p := positive d n
  have l := positive d (n+1)
  have g : t=finish d x e → 0<e.short → across d x e<t := by
    intro y j
    have u := shortLength_eq d n
    rw [y,finish,shortTime v j]
    omega
  rw [beacon]
  split
  · obtain _|s := t
    · omega
    have j := (prepare m _ p s).2.2.2
    unfold across at g
    omega
  split
  · have j := longPositive (hold m (walk x e)) p
      (show 0<t-walk x e by omega)
    omega
  rw [(timings v).2.1]
  have u : 0<e.short := by
    by_cases f : e.short=0
    · rw [finish,f,budget,Nat.mul_zero] at k
      omega
    omega
  have s := (shortFinal d n m).1
  have y : finish d x e=across d x e+shortLength d n := by rw [finish,shortTime v u]
  constructor
  · intro l
    refine ⟨?_,u⟩
    by_cases q : t<finish d x e
    · exact False.elim (s.2 (t-across d x e) (by omega) l)
    omega
  rintro ⟨q,_⟩
  rw [q,y,Nat.add_sub_cancel_left]
  exact s.1

theorem one (v : Read d x (width d n) e) (b : e.bit=some true) :
    e.short=0 ∧ changed d e.port e.long=true := by
  obtain ⟨_,_,_,k⟩ := v
  split at k
  · exact ⟨k.1,by assumption⟩
  rw [b] at k
  split at k <;> simp at k

theorem stowed (v : Read d x (width d n) e) (b : e.bit=some true)
    (m : Mode) (h : finish d x e<t) :
    0<site (beacon d m x (width d n) e t) := by
  have k := h
  unfold finish across at k
  rw [beacon,if_neg (by omega),if_neg (by unfold across;omega),if_neg (by omega),
    after,if_pos (one v b).2,(timings v).2.1,(park m (positive d (n+1))).1]
  exact (park m (positive d (n+1))).2

end Rule30.ForwardWitness
