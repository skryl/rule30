import Rule30.TagRelayTwinEdit

/-! An arbitrarily late generated renewal is required for continued
nontermination. Forcing just its physical pin low loses the appendant,
leaves two zeros, then causes the fixed empty detector to fire. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Rotor.Front.Pair.Compass.Siren (after add)
open Pins (date)
open QueueVeto (trial live place)
open Prefix (edit event)

def atRenewal (v : Bool) : QueueVeto.State := ⟨⟨2,by decide⟩,[v,false,false]⟩
def rest := CTS.next (atRenewal false)

variable {x : Row} {r s m : Nat} {a b : Bool}

theorem renewal (r s n : Nat) (b : Bool) :
    let k := renew r s n
    after (beginAt r s (!b) b) k=atRenewal true ∧
    (after (beginAt r s (!b) b) (k+1)).tape=[false,false]++live ∧
    rest.tape=[false,false] := by
  refine ⟨?_,(lap _ _ _ _).2,rfl⟩
  rw [exchange,renew,add _ (done r s),sameQueue,add,(QueueVeto.laps n).done]
  rfl

theorem remaining (j : Nat) :
    head (after rest j)=false ∧ (CTS.halted (after rest j) ↔ 2≤j) := by
  have h (n : Nat) : after rest (2+n)=after rest 2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,add,ih];rfl
  rcases j with _|_|j
  · unfold CTS.halted;decide
  · unfold CTS.halted;decide
  rw [show j+1+1=2+j by omega,h]
  exact ⟨rfl,iff_of_true rfl (by omega)⟩

private theorem noMore (l : done r s+2<m) :
    head (after (beginAt r s false false) m)=false := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show done r s≤m by omega)
  rw [add,resumed,←(steady _ _ _).1,
    show cell false false u=3 by rw [cell];simp [alert];omega]
  unfold tail
  split <;> rfl

theorem Ready.decision (g : Ready x r s a b) (v : Bool) :
    let t := event (trial r s)
    run x t 1184=alert a b ∧
    edit x (place r) v t 1184=alert v b ∧
    edit x (spare r s) v t 1184=alert a v := by
  have l := bounds r s
  dsimp only
  rw [g.pin,g.future (@first r s a b v) (by unfold trial;omega),
    g.future (@second r s a b v) (by unfold trial;omega),
    (before _ _ _ _).done,(before _ _ _ _).done,(before _ _ _ _).done,
    (atTest _ _).1,(atTest _ _).1,(atTest _ _).1]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.heads (g : Ready x r s (!b) b) (n : Nat) :
    let k := renew r s n
    run x (event k) 1184=true ∧ run x (event (k+5)) 1184=true ∧
    (∀i,edit x k false (event k) i≠run x (event k) i ↔ i=1184) ∧
    ∀j,edit x k false (event (k+1+j)) 1184=head (after rest j) := by
  have h (u : Nat) : run x (event (renew r s u)) 1184=true := by
    rw [g.pin,(renewal _ _ _ _).1];rfl
  dsimp only
  rw [show renew r s n+5=renew r s (n+1) by unfold renew;omega]
  refine ⟨h _,h _,?_,?_⟩
  · intro i
    have z := Prefix.single x (renew r s n) i
    rwa [h] at z
  intro j
  rw [g.future (@late r s n b) (by omega),noMore (by unfold renew;omega),(remaining _).1]

theorem lateEmpty (r s n : Nat) (b : Bool) (t : Nat) :
    revised r s (!b) b false false (renew r s n) true t ↔
      ∃j,t=date (renew r s n+4+5*j) := by
  constructor
  · rintro ⟨k,h,d,v⟩
    by_cases l : k≤renew r s n
    · rw [if_pos l,status,if_pos rfl,exactEmpty] at v
      cases b <;> simp at v
    obtain ⟨a,w⟩ := d
    change (k-done r s)%5=1 at w
    refine ⟨(k-(renew r s n+4))/5,?_⟩
    rw [←show k=renew r s n+4+5*((k-(renew r s n+4))/5) by unfold renew at *;omega,h]
  rintro ⟨j,rfl⟩
  refine ⟨_,rfl,⟨by unfold renew;omega,?_⟩,?_⟩
  · change _=1;unfold renew;omega
  rw [if_neg (by omega),status,if_pos rfl,exactEmpty]
  exact ⟨rfl,by rw [show timeToEmpty false=5 by rfl];unfold renew;omega⟩

theorem lateMarked (r s n : Nat) (b : Bool) (t : Nat) :
    revised r s (!b) b false false (renew r s n) false t ↔
      ∃j,j≤n ∧ t=date (done r s+5*j) ∧ b=true := by
  constructor
  · rintro ⟨k,h,⟨l,z⟩,v⟩
    change (k-done r s)%5=0 at z
    by_cases y : k≤renew r s n
    · rw [if_pos y] at v
      refine ⟨(k-done r s)/5,by unfold renew at y;omega,?_,by simpa [status,alert] using v⟩
      rwa [←show k=done r s+5*((k-done r s)/5) by omega]
    simp [y,status,alert] at v
  rintro ⟨j,l,rfl,rfl⟩
  refine ⟨_,rfl,⟨by omega,?_⟩,?_⟩
  · change _=0;omega
  rw [if_pos (by unfold renew;omega)];rfl

theorem Ready.veto (g : Ready x r s (!b) b) (n t : Nat) :
    let k := renew r s n
    let w := edit x k false
    ¬(alarm true).fires (run x t) ∧
    ((alarm true).fires (w t) ↔ ∃j,t=date (k+4+5*j)) ∧
    ((alarm false).fires (w t) ↔ ∃j,j≤n ∧ t=date (done r s+5*j) ∧ b=true) ∧
    ∀u,columnWord u w t ↔ (alarm u).fires (w t) := by
  have h := g.changed (@late r s n b)
  refine ⟨?_,(h true t).1.trans (lateEmpty _ _ _ _ _),(h false t).1.trans (lateMarked _ _ _ _ _),
    fun u => (h u t).2.trans (h u t).1.symm⟩
  intro f
  have z := (halts _ _ _ _).mp (g.both.2.mp ⟨t,f⟩)
  cases b <;> contradiction

end Rule30.TagRelay.Veto.Twin
