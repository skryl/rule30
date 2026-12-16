import Rule30.QuickLibrarySteerPicketCascadeTable

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cascade
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

structure Marker (x : Row) (d : Nat) : Prop where
  head : Head x
  word : ∃p : Nat × Nat,names p d=true ∧ Has x 0 p.1 p.2

variable {x : Row} {d : Nat}

theorem Marker.move (h : Marker x d) :
    x 2=decide (d≠0) ∧ (d≠0 → Marker (run x 4) (tail d)) := by
  obtain ⟨p,u,v⟩ := h.word
  simp only [names,List.any_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨q,k,s⟩,l,rfl,rfl⟩ := u
  have g := List.all_eq_true.mp checked _ l
  simp only [ok,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  have b := (v 2 g.1.1).symm.trans g.1.2
  refine ⟨b,?_⟩
  intro f
  obtain ⟨a,c⟩ := g.2.resolve_left f
  obtain ⟨y,e,r⟩ := Cone.variableChoices (h.head.data v) a
  have z := c y e
  rw [show (-4:Int)+↑(4:Nat)=0 by decide,show min y.1 p.1=y.1 by omega] at r
  rw [decide_eq_true f] at b
  exact ⟨h.head.next b,y,z.2,r⟩

theorem Marker.tripAt (h : Marker x d) (e : d<255) : trip x d := by
  induction d generalizing x with
  | zero => exact ⟨fun k l => by omega,h.move.1⟩
  | succ d ih =>
    have g := h.move.2 (by omega)
    rw [tail,if_neg (by omega),Nat.add_sub_cancel] at g
    exact trip.prev (h.move.1.trans (decide_eq_true (by omega))) (ih g (by omega))

theorem Marker.never (h : Marker x 255) (m : Nat) : quiet x m := by
  intro k unused
  clear unused
  have a : Marker (run x (4*k)) 255 := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Nat.mul_succ,run_add]
      exact ih.move.2 (by decide)
  exact a.move.1


theorem Marker.result (h : Marker x d) (l : d≤255) : answer x d := by
  unfold answer
  split
  · next e =>
    subst d
    intro t
    exact h.head.beforeTrip (h.never (t+1)) _ (by omega)
  exact h.head.first (h.tripAt (by omega))


structure Page (x : Row) (i : Nat) : Prop where
  head : Head x
  small : i<15
  word : ∃z∈(sheet i).2,Has x 0 (sheet i).1 z

variable {i : Nat}

theorem Page.progress (h : Page x i) :
    x 2=true ∧ x 9=decide (i≠8) ∧
      (i≠8 → Page (run x 4) (successor i)) ∧
      ∀e,eligible i e=true → Marker (setPin x e) (late i e) := by
  obtain ⟨z,t,v⟩ := h.word
  have g := allPages ⟨i,h.small⟩
  simp only [audit,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨l,q,p⟩,u⟩,a,b⟩ := g z t
  have m : x 2=true := (v 2 (by omega)).symm.trans q
  refine ⟨m,(v 9 l).symm.trans p,?_,?_⟩
  · intro e
    have r := Cone.choices (h.head.data v) (u.resolve_left e)
    rw [show (-4:Int)+↑(4:Nat)=0 by decide] at r
    have k := h.small
    exact ⟨h.head.next m,by unfold successor;split <;> omega,r⟩
  intro e y
  have k : fit (sheet i).1 z i e=true := by cases e <;> assumption
  simp only [fit,y,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at k
  obtain ⟨r,g,f,j,u⟩ := k
  have w : Has (setPin x e) 0 (sheet i).1 (toggle ((sheet i).1,z) e).2 := by
    apply changed (p:=toggle ((sheet i).1,z) e)
    simpa only [toggle,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using v
  refine ⟨h.head.edit e,r.1,?_,?_⟩
  · simp only [names,List.any_eq_true,decide_eq_true_eq]
    exact ⟨r,g,rfl,f.symm⟩
  intro k small
  rw [←u,Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and]
  exact w k (by omega)

end Rule30.Quick.Seven.Library.Steer.Picket.Cascade
