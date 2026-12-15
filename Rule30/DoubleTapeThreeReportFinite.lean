import Rule30.DoubleTapeThreeReportStock

/-!
Exact finite reporting at every tick. The clock can stop after
any marked boundary. The same result applies to any remaining
finite suffix satisfying the lower-tape and trit hypotheses.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
open Ruler Routing.Op
set_option Elab.async false

variable {s p : Cycle.Stream} {r : Flags} {q : State} {x y : Row} {m n i t k : Nat}

theorem later (m : Nat) (p : Cycle.Stream) (i k : Nat) :
    clock m p i+k≤clock m p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc i k 1,clock,period,wait]
    omega

theorem mono (m : Nat) (p : Cycle.Stream) (le : i≤n) :
    clock m p i+(n-i)≤clock m p n := by
  simpa only [Nat.add_sub_of_le le] using later m p i (n-i)

theorem copy {b : Nat} (h : Safe.Here b x q)
    (same : ∀ j : Int, j≥-2-↑(Safe.size b) → y j=x j) : Safe.Here b y q := by
  refine ⟨?_,h.2.copy (fun _ _ => same _ (by omega))⟩
  intro j lo hi
  exact (same _ (by omega)).trans (h.1 j lo hi)

theorem force (h : Safe.Here (k+1) x q) : Drive (run x 404) 0 := by
  obtain ⟨y,a,e⟩ := h.complete
  intro j lo hi
  have v := Ruler.same e 404 (j-↑(404:Nat)) (by unfold Safe.size;omega)
  rw [frame,frame,Int.sub_add_cancel] at v
  have d : Drive (run y 404) 0 := a.next.lower.drive
  exact v.trans (d j lo hi)

def target (m : Nat) (p : Cycle.Stream) (r : Flags) (n i : Nat) :=
  load (wrap m p r) (slots m*i) (length m n-slots m*i)

def Tail (m : Nat) (p : Cycle.Stream) (r : Flags) (n i : Nat) (x : Row) (q : State) :=
  Down x (target m p r n i) ∧ Mode x q

theorem start (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) (n : Nat) :
    Tail m p r n 0 (row m p r q n) q := by
  rw [Tail,target,Nat.mul_zero,Nat.sub_zero]
  exact mounted _ _ _

private theorem cost (m : Nat) (p : Cycle.Stream) (r : Flags) (le : i≤n) :
    Cycle.time (wrap m p r) (slots m*i+(length m n-slots m*i))-
      Cycle.time (wrap m p r) (slots m*i)=date m p n-clock m p i := by
  have h : slots m*i≤length m n := Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_add_right _ _)
  rw [Nat.add_sub_of_le h,date_time,clock_time]

theorem Tail.complete (h : Tail m p r n i x q) (le : i≤n) :
    ∃ y, Site m p r i y q ∧ ∀ j : Int, j≥-2-↑(date m p n-clock m p i : Nat) → y j=x j := by
  let y : Row := fun j => if j< -2 then Cycle.tape (wrap m p r) (slots m*i) (j+2) else x j
  refine ⟨y,⟨?_,h.2.copy (fun _ _ => if_neg (by omega))⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=Cycle.tape (wrap m p r) (slots m*i) (j+ -2+2)
      from if_pos (by omega),show j+ -2+2=j by omega]
  intro j lo
  unfold y
  split
  · have a := h.1 (j+2) (by omega)
    rw [shift,show j+2+ -2=j by omega] at a
    have b := match_prefix (wrap m p r) (slots m*i) (length m n-slots m*i)
    rw [cost _ _ _ le] at b
    exact (a.trans (b _ (by omega) (by omega))).symm
  rfl

theorem compare (h : ∀ j : Int, j≥-2-↑(date m p n-clock m p i : Nat) → y j=x j) (le : i≤n)
    (lt : t≤clock m p n-clock m p i) (j : Int) (lo : -2-↑(Safe.size (3*m+1))≤j) :
    run y t j=run x t j := by
  have e := mono m p le
  have v := Ruler.same h t (j-t) (by unfold date Safe.size at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at v

private theorem reached (h : Site m p r i y q) (le : i≤n) :
    ∃ s, Site m p r n (run y (clock m p n-clock m p i)) s := by
  obtain ⟨d,rfl⟩ := Nat.le.dest le
  induction d with
  | zero => rw [Nat.add_zero,Nat.sub_self,run];exact ⟨q,h⟩
  | succ d ih =>
    obtain ⟨s,u⟩ := ih (by omega)
    have e := later m p i d
    rw [←Nat.add_assoc i d 1,clock,show clock m p (i+d)+period m p (i+d)-clock m p i=
      clock m p (i+d)-clock m p i+period m p (i+d) by omega,run_add]
    exact ⟨_,u.step.2⟩

theorem Tail.late (h : Tail m p r n i x q) (le : i≤n) (flag : r n=true)
    (lt : clock m p n-clock m p i<t) : ¬(Safe.alarm (3*m+1)).fires (run x t) := by
  intro hit
  rw [Safe.hit] at hit
  have e := mono m p le
  by_cases early : t≤clock m p n-clock m p i+404*(3*m+1)
  · obtain ⟨y,a,b⟩ := h.complete le
    obtain ⟨s,z⟩ := reached a le
    have marker := copy (z.long flag) (fun j lo => (compare b le (Nat.le_refl _) j lo).symm)
    have f := gap marker (t:=t-(clock m p n-clock m p i)) (by
      rw [←run_add,Nat.add_sub_of_le (by omega)]
      exact hit.first) (by omega)
    omega
  have u := finish (s:=wrap m p r) (i:=slots m*i) (k:=length m n-slots m*i) h.1 h.2
  rw [cost _ _ _ le] at u
  obtain ⟨d,s,a⟩ := u
  have f := force hit
  rw [←run_add,show t+404=(date m p n-clock m p i)+(t+404-(date m p n-clock m p i))
    by unfold date;omega,run_add] at f
  exact Finish.silent d a _ f

theorem Tail.quiet (h : Tail m p r n i x q) (le : i≤n) (flag : r n=true)
    (off : ∀ y, Site m p r i y q → ∀ t, ¬(Safe.alarm (3*m+1)).fires (run y t)) (t : Nat) :
    ¬(Safe.alarm (3*m+1)).fires (run x t) := by
  by_cases early : t≤clock m p n-clock m p i
  · obtain ⟨y,a,b⟩ := h.complete le
    intro g
    exact off y a t (Safe.hit.mpr (copy (Safe.hit.mp g) (compare b le early)))
  exact h.late le flag (by omega)

theorem exact_time (b : fits m p) (flag : r n=true) (q : State) (t : Nat) :
    (Safe.alarm (3*m+1)).fires (run (row m p r q n) t) ↔
      ∃ i, i≤n ∧ t=clock m p i ∧ r i=true ∧ Cycle.state p q i=0 := by
  by_cases e : t≤clock m p n
  · have z (j : Int) (lo : -2-↑(Safe.size (3*m+1))≤j) :
        run (row m p r q n) t j=run (input m p r q) t j := by
      have v := Ruler.same (low m p r q n) t (j-t) (by unfold date Safe.size at *;omega)
      rwa [frame,frame,Int.sub_add_cancel] at v
    have g : (Safe.alarm (3*m+1)).fires (run (row m p r q n) t) ↔
        (Safe.alarm (3*m+1)).fires (run (input m p r q) t) := by
      rw [Safe.hit,Safe.hit]
      exact ⟨fun a => copy a (fun _ i => (z _ i).symm),fun a => copy a z⟩
    rw [g,Report.exact_time b]
    constructor
    · rintro ⟨i,rfl,u⟩
      refine ⟨i,?_,rfl,u⟩
      by_cases gt : i≤n
      · exact gt
      have := mono m p (show n≤i by omega)
      omega
    rintro ⟨i,_,u⟩
    exact ⟨i,u⟩
  constructor
  · intro a
    exact False.elim ((start _ _ _ _ _).late (Nat.zero_le _) flag (by rw [clock];omega) a)
  rintro ⟨i,lo,rfl,_⟩
  have := mono m p lo
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
