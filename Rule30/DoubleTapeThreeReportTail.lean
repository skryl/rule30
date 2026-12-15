import Rule30.DoubleTapeThreeReportRun

/-!
Cut and resume inside a finite reporting tape. Each payload has
the exact remaining lower tape. The last phase can be reached from
an arbitrary replacement trit, and no tape beyond the cut is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
open Ruler
set_option Elab.async false

variable {m n i j t : Nat} {r : Flags} {p : Cycle.Stream} {x : Row} {q : State}

private theorem advance (s : Cycle.Stream) (i k : Nat)
    (a : Down x (load s i k)) (b : Mode x q) (le : j≤k) :
    let y := run x (Cycle.time s (i+j)-Cycle.time s i)
    Down y (load s (i+j) (k-j)) ∧ ∃ v, Mode y v := by
  induction j with
  | zero => rw [Nat.add_zero,Nat.sub_self,run,Nat.sub_zero];exact ⟨a,q,b⟩
  | succ j ih =>
    obtain ⟨d,u,h⟩ := ih (by omega)
    rw [show k-j=k-(j+1)+1 by omega,load] at d
    obtain ⟨_,e,f⟩ := Op.send (o:=s (i+j)) d h
    have z := Cycle.later s i j
    rw [←Nat.add_assoc i j 1,Cycle.time,show Cycle.time s (i+j)+(s (i+j)).period-Cycle.time s i=
      Cycle.time s (i+j)-Cycle.time s i+(s (i+j)).period by omega,run_add]
    exact ⟨e,_,f⟩

theorem Tail.payload (h : Tail m p r n i x q) (lt : i<n) :
    let y := run x (wait m)
    Down y ((p i).make (target m p r n (i+1))) ∧ Mode y q := by
  have e := Nat.mul_le_mul_left (slots m) (show i+1≤n from lt)
  have eq : slots m*i+(3*m+4)+1=slots m*(i+1) := by rw [Nat.mul_succ];unfold slots;omega
  have b : slots m*i+(3*m+4)<length m n := by unfold length;omega
  have d := (advance (wrap m p r) (slots m*i) (length m n-slots m*i) h.1 h.2
    (show 3*m+4≤length m n-slots m*i by omega)).1
  rw [show length m n-slots m*i-(3*m+4)=length m n-slots m*(i+1)+1 by omega,
    load,eq,Report.payload,guard_time _ _ _ _ _ (by omega),Nat.add_sub_cancel_left] at d
  refine ⟨d,?_⟩
  obtain ⟨y,a,f⟩ := h.complete (Nat.le_of_lt lt)
  apply a.leave.2.copy
  intro j lo
  have c := mono m p (show i+1≤n from lt)
  rw [clock,period] at c
  have v := Ruler.same f (wait m) (j-↑(wait m)) (by unfold date;omega)
  rw [frame,frame,Int.sub_add_cancel] at v
  exact v.symm

theorem Tail.step (h : Tail m p r n i x q) (lt : i<n) :
    (p i).Trace (run x (wait m)) q ∧
    Tail m p r n (i+1) (run x (period m p i)) ((p i).next q) := by
  obtain ⟨d,k⟩ := h.payload lt
  rw [period,run_add]
  exact Op.send d k

theorem Tail.here (h : Tail m p r n i x q) (le : i≤n) : Safe.Here (3*m) x q := by
  obtain ⟨y,b,e⟩ := h.complete le
  have a := mono m p le
  exact copy b.here (fun j lo => (e j (by unfold date Safe.size at *;omega)).symm)

theorem Tail.mark (h : Tail m p r n i x q) (le : i≤n) :
    (Safe.alarm (3*m+1)).fires x ↔ r i=true ∧ q=0 := by
  obtain ⟨y,b,e⟩ := h.complete le
  have a := mono m p le
  have z (j : Int) (lo : -2-↑(Safe.size (3*m+1))≤j) : y j=x j :=
    e j (by unfold date Safe.size at *;omega)
  rw [←b.mark,Safe.hit,Safe.hit]
  exact ⟨fun f => copy f z,fun f => copy f (fun _ l => (z _ l).symm)⟩

theorem Tail.exact (h : Tail m p r n i x q) (lt : i<n) (b : fits m p)
    (v : t<period m p i) :
    (Safe.alarm (3*m+1)).fires (run x t) ↔ t=0 ∧ r i=true ∧ q=0 := by
  obtain ⟨y,c,e⟩ := h.complete (Nat.le_of_lt lt)
  have u := mono m p (show i+1≤n from lt)
  rw [clock] at u
  have z := compare e (Nat.le_of_lt lt) (show t≤clock m p n-clock m p i by omega)
  rw [←c.exact b v,Safe.hit,Safe.hit]
  exact ⟨fun f => copy f z,fun f => copy f (fun _ l => (z _ l).symm)⟩

theorem Tail.terminal (h : Tail m p r n n x q) (flag : r n=true) (t : Nat) :
    (Safe.alarm (3*m+1)).fires (run x t) ↔ t=0 ∧ q=0 := by
  by_cases z : t=0
  · subst t
    rw [run,h.mark (Nat.le_refl _),flag]
    simp
  exact iff_of_false (h.late (Nat.le_refl _) flag (by omega)) (fun a => z a.1)

theorem Tail.approach (h : Tail m p r n i (run x t) q) (le : i≤n)
    (b : t≤404*(3*m+1)) (lt : j<t) : ¬(Safe.alarm (3*m+1)).fires (run x j) := by
  intro a
  rw [Safe.hit] at a
  have e := gap a (t:=t-j) (by
    rw [←Rule30.run_add,show j+(t-j)=t by omega]
    exact (h.here le).first) (by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
