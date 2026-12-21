import Rule30.GridRevisitMajorityHigherShiftWordPins

/-!
Compare designated sites of the initial row with a fixed reference
at the same addresses. The first mismatch gives the exact first
failed transition after an ordinary launch. The presence of any
mismatch is a condition on the all-time alarm.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open LampStop.Borrow.Script (Job)
open HiddenTile.Register (detector)
set_option maxHeartbeats 1300000
set_option Elab.async false

def differs (F : List Bool → Row) (t r : Nat) (v : List Job) (w : List Bool) (k : Nat) :=
  let i := pin t r v w.length k
  F (List.replicate w.length false) i≠F w i

variable {F : List Bool → Row} {t r n k : Nat} {v : List Job} {u w z : List Bool} {b : Bool}

theorem emptyWord (e : found w=false) : w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have q : a=false ∧ found w=false := by simpa [found] using e
    rw [q.1,List.length_cons,List.replicate_succ]
    exact congrArg (List.cons false) (ih q.2)

theorem setWord (e : found w=true) : ∃u z,w=u++true::z ∧ found u=false := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases a with
    | true => exact ⟨[],w,rfl,rfl⟩
    | false =>
      obtain ⟨u,z,h,q⟩ := ih (by simpa [found] using e)
      exact ⟨false::u,z,by rw [h,List.cons_append],q⟩

theorem Placed.first (h : Placed F t r v) (z : List Bool) (e : found u=false) :
    let w := u++true::z
    (∀j<u.length,¬differs F t r v w j) ∧ differs F t r v w u.length := by
  let w := u++true::z
  let y := u++false::List.replicate z.length false
  have a : y.length=w.length := by simp [y,w]
  have g : found y=false := by
    simpa [y,found] using e
  have d := emptyWord g
  rw [a] at d
  have q : Rightmost (F y) (F w) (pin t r v w.length u.length) :=
    h.head (by simp) (by simp [w];omega)
  rw [d] at q
  exact ⟨fun j l neq=>neq (q.2 _ (beforePin _ _ _ _ l)),q.1⟩

theorem Placed.any (h : Placed F t r v) (w : List Bool) :
    found w=true ↔ ∃j,j<w.length ∧ differs F t r v w j := by
  constructor
  · intro e
    obtain ⟨u,z,rfl,d⟩ := setWord e
    exact ⟨u.length,by simp,(h.first z d).2⟩
  rintro ⟨j,_,d⟩
  cases e : found w with
  | true => rfl
  | false => exact False.elim (d (by rw [←emptyWord e]))

theorem Placed.earliest (h : Placed F t r v) (e : k<w.length)
    (l : ∀j<k,¬differs F t r v w j) (d : differs F t r v w k) :
    ∃u z,w=u++true::z ∧ found u=false ∧ u.length=k := by
  obtain ⟨u,z,rfl,g⟩ := setWord ((h.any w).mpr ⟨k,e,d⟩)
  have q := h.first z g
  refine ⟨u,z,rfl,g,?_⟩
  have a : k≤u.length := by apply Classical.byContradiction;intro c;exact l _ (by omega) q.2
  have c : u.length≤k := by apply Classical.byContradiction;intro f;exact q.1 _ (by omega) d
  omega

theorem Placed.trigger (h : Placed F t r v) (g : Installed (F w) false t r w v)
    (e : k<w.length) (l : ∀j<k,¬differs F t r v w j) (d : differs F t r v w k) :
    let x := run (F w) t
    let p := origin t r w v
    let s := beginAt r+2*k
    (∀i<s,¬broken x p i) ∧ broken x p s ∧
      (run x (s+1) (p-↑(s+1:Nat)),run x (s+1) (p-↑(s+1:Nat)+1))=(true,false) := by
  obtain ⟨u,z,rfl,q,rfl⟩ := h.earliest e l d
  have a := Route.first g q
  have c := (Route.digit g).2.2
  rw [emits,q] at c
  exact ⟨a.1,a.2,c⟩

theorem Placed.alarmAt (h : Placed F t r []) (g : Installed (F w) b t r w []) (s : Nat) :
    detector.fires (run (F w) s) ↔ s=alarm t r w [] ∧
      ((∃j,j<w.length ∧ differs F t r [] w j) ∨ b=true) := by
  rw [g.detect,LampStop.Borrow.Script.value,emits,Bool.or_eq_true,h.any]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
