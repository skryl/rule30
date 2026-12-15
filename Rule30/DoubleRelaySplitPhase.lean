import Rule30.DoubleRelaySplitLock

/-!
An arbitrary phase of the same countdown. This prefix condition
lets one insert a fresh X head between instruction boundaries.
No knowledge of a single cell east of the head is required.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split

open Ruler Packet

def First (x : Row) (n : Nat) :=
  alarm.fires (run x n) ∧ ∀ t<n, ¬alarm.fires (run x t)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem approaching (d : Fin 6) :
    ¬∀ i : Fin 5, (evolve (profile true) (512-(d.val+1))).testBit
      (9+d.val+1+i.val)=alarm.pattern.get i := by
  decide +revert +kernel

variable {x : Row} {r y : Nat}

theorem Ready.silent (h : Ready x r y) (t : Nat) (a : t<512*r) (b : t<512*y) :
    ¬alarm.fires (run x t) := by
  intro f
  by_cases p : t+7≤512*y
  · have g : run x t 13=true := f ⟨4,by decide⟩
    rw [(h.front _ (by omega)).2 _ (by omega) (by unfold line;omega)] at g
    contradiction
  let d : Fin 6 := ⟨512*y-t-1,by omega⟩
  have q : t+(d.val+1)=512*y := by dsimp [d];omega
  apply approaching d
  intro i
  have hi : i.val<5 := i.isLt
  have g := f i
  rw [show alarm.start=9 by rfl,h.lower _ _ (by unfold line;omega),bank,Contact.beforePlace,
      show 9+(i.val:Int)+512*y-t=↑(9+d.val+1+i.val:Nat) by omega,
      show t=512*(y-1)+(512-(d.val+1)) by omega,Ruler.add] at g
  exact (((Balance.loaded y).many (y-1)).top _ _).trans g

structure Phase (x : Row) (r y t : Nat) : Prop where
  west : Contact.Before x (run (bank y) t) (line r-t)
  mark : x (line r-t)=true

variable {t : Nat}

theorem Ready.phase (h : Ready x r y) (t : Nat) (ok : 2*t≤512*r+512*y) :
    Phase (run x t) r y t := ⟨h.lower t,(h.front _ ok).1⟩

theorem Phase.blank (h : Phase x r y t) (j : Int) (lo : 20-512*(y:Int)+t≤j)
    (hi : j<line r-t) : x j=false := by
  rw [h.west _ hi]
  have g := setup r y
  rw [←g.lower _ _ hi]
  exact (g.front t (by unfold line at hi;omega)).2 _ lo hi

theorem Phase.next (h : Phase x r y t) (ok : 2*(t+1)≤512*r+512*y) :
    Phase (Rule30.step x) r y (t+1) := by
  constructor
  · intro j hj
    rw [run,Rule30.step,Rule30.step,h.west _ (by omega),h.west _ (by omega),h.west _ (by omega)]
  rw [Rule30.step,h.blank _ (by unfold line;omega) (by omega),
      h.blank _ (by unfold line;omega) (by omega),show line r-↑(t+1:Nat)+1=line r-t by omega,h.mark]
  rfl

theorem Phase.after (h : Phase x r y t) (n : Nat) (ok : 2*(t+n)≤512*r+512*y) :
    Phase (run x n) r y (t+n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih (by omega)).next ok

theorem Phase.checkpoint (h : Phase x r y t) (i : Nat) (lo : t≤512*i) (a : i≤r) (b : i≤y) :
    Ready (run x (512*i-t)) (r-i) (y-i) := by
  have v := h.after (512*i-t) (by omega)
  rw [Nat.add_sub_of_le lo] at v
  have u : line (r-i)=line r-↑(512*i:Nat) := by unfold line;omega
  constructor
  · intro j hj
    rw [u] at hj
    rw [v.west _ hj,←(setup r y).lower _ _ hj,(live r y i a b).west _ (by rw [u];omega)]
  rw [u];exact v.mark

theorem Phase.strict (h : Phase x r y t) (lt : r<y) (lo : t≤512*r+7) :
    First x (512*r+7-t) := by
  constructor
  · have g := h.after (512*r+7-t) (by omega)
    rw [Nat.add_sub_of_le lo] at g
    have z : line r-↑(512*r+7:Nat)=13 := by unfold line;omega
    intro i
    have hi : i.val<5 := i.isLt
    by_cases e : i.val=4
    · rw [show i=⟨4,by decide⟩ by apply Fin.ext;exact e]
      have v := g.mark
      rw [z] at v
      exact v
    have w : ∀ i : Fin 5, i.val≠4 → alarm.pattern.get i=false := by decide
    rw [w i e,show alarm.start=9 by rfl,g.blank _ (by omega) (by omega)]
  intro n early f
  have v : run x n 13=true := f ⟨4,by decide⟩
  rw [(h.after _ (by omega)).blank _ (by omega) (by unfold line;omega)] at v
  contradiction

theorem Phase.iff (h : Phase x r y t) (a : t≤512*r+7) (b : t≤512*y) :
    alarm.eventually x ↔ r<y := by
  constructor
  · rintro ⟨n,f⟩
    by_cases l : r<y
    · exact l
    by_cases p : t+n<512*y
    · have g := h.after n (by omega)
      apply False.elim
      apply (setup r y).silent (t+n) (by omega) p
      intro i
      have hi : i.val<5 := i.isLt
      have k : alarm.start+↑i.val<line r-↑(t+n:Nat) := by
        rw [show alarm.start=9 by rfl];unfold line;omega
      rw [(setup r y).lower _ _ k,←g.west _ k]
      exact f i
    have v := h.checkpoint y b (by omega) (by omega)
    rw [Nat.sub_self] at v
    exact (v.never ⟨n-(512*y-t),by rw [←run_add,Nat.add_sub_of_le (by omega)];exact f⟩).elim
  intro lt
  exact ⟨_,(h.strict lt a).1⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
