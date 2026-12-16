import Rule30.QueueVetoConvoyScan

/-! Only the generated mark causes Siren to start. The other
execution stays live and never produces its marker. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192

theorem clear (u : Word) (n : Nat) : none∉copies (plain u) n := by
  rw [←packs];simp [Siren.plain]

theorem fires (b : Bool) (n t : Nat) : Siren.Burst (current b n t).tape ↔
    ∃ i, 4*i<t ∧ tag.marked (after (start b n) i) :=
  (Siren.test _).symm.trans (Siren.onset tag (source b n) t)

theorem generated (n : Nat) : Siren.First tag (start false n) (12*(width n+2)) := by
  let k := 12*(width n+2)
  have s : first n=4*k := by unfold first k;omega
  have h : ¬Siren.Burst (current false n (first n)).tape := by
    rw [writes]
    change ¬Siren.Burst (Siren.render _)
    rw [Siren.occurs,List.mem_append,List.mem_append]
    rw [←packs]
    simp [pad,Siren.plain]
  have e : Siren.Burst (current false n (first n+1)).tape := by
    rw [append,writes]
    have q : ∃u, pad false++copies (plain a) (width n)++plain z=some true::u := by
      obtain ⟨m,o⟩ := Nat.exists_eq_succ_of_ne_zero (show width n≠0 by unfold width;omega)
      rw [o,copies];exact ⟨_,rfl⟩
    obtain ⟨u,q⟩ := q
    rw [q,block,Siren.midway _ _ _ _ _ (by decide) (by decide)]
    exact List.mem_append_right _ (show none∈[none] by simp)
  obtain ⟨i,l,g⟩ := (fires ..).mp e
  have a : ∀i<k,¬tag.marked (after (start false n) i) :=
    fun j u v => h ((fires ..).mpr ⟨j,by omega,v⟩)
  have z : i=k := by
    have : ¬i<k := fun y => a i y g
    omega
  rw [z] at g
  exact ⟨g,a⟩

theorem quiet (n i : Nat) : ¬tag.marked (after (start true n) i) := by
  intro a
  have g := (fires true n (second n+48*(i+1))).mpr ⟨i,by omega,a⟩
  rw [eternal] at g
  change Siren.Burst (Siren.render (steady n)) at g
  rw [Siren.occurs,steady,List.mem_append] at g
  exact g.elim (by simp [west,Siren.plain]) (clear _ _)

theorem marked (b : Bool) (n : Nat) :
    Halts CTS.next tag.marked (start b n) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(generated n).1⟩ rfl
  exact iff_of_false (fun ⟨i,a⟩ => quiet n i a) (by decide)

theorem noBurst (n t : Nat) : ¬Siren.Burst (current true n t).tape := by
  rw [fires]
  exact fun ⟨i,_,e⟩ => quiet n i e

private theorem frozen (s : CTS.Config program) (h : CTS.halted s) (i : Nat) :
    after s i=s := by
  have e : CTS.next s=s := by
    cases s with
    | mk ph w =>
      change w=[] at h
      subst w;rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [after,iterateSource,e];exact ih

theorem active (b : Bool) (n k : Nat) : live program (input b n) k := by
  intro i _ h
  change CTS.halted (current b n i) at h
  have f (j : Nat) (e : i≤j) : (current b n j).tape=[] := by
    rw [show j=i+(j-i) by omega,append,frozen _ h]
    exact h
  cases b
  · have g := (fires false n (first n+i+1)).mpr
      ⟨_,by unfold first;omega,(generated n).1⟩
    rw [f _ (by omega)] at g
    exact Siren.nil g
  have g := f (second n+48*i) (by omega)
  rw [eternal] at g
  exact List.cons_ne_nil _ _ g

end Rule30.QueueVeto.Convoy
