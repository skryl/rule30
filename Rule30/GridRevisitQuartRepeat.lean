import Rule30.GridRevisitQuartCell
import Rule30.GridRevisitQuartPeriod

/-!
Every return, including any return on an infinite periodic program,
presents a new independent two-cell interface. Replacing just those
two bits at any visit gives the full subsequent trajectory of that
register value. This is an intervention for testing causality.
The ordinary trajectory needs no changes to the row.
-/
namespace Rule30.Grid.Revisit.Quart.Raw
open HiddenTile
open Routing.Op (LeftEq)

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | r+1 => load (f n) (build f (n+1) r)

def supply (f : Feed) (n : Nat) : Row := fun i =>
  if i<0 then build f n ((-i).toNat/12000+1) i else false

def visits (f : Feed) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => visits f n k+duration (f (n+k))

def row (f : Feed) (s : State) := seed (supply f 0) s

variable {x : Row} {s : State} {f : Feed} {n p : Nat}

theorem stable (v : Valid f) (n r q : Nat) (i : Int) (l : i<0)
    (b : -i≤12000*↑r) (c : -i≤12000*↑q) : build f n r i=build f n q i := by
  induction r generalizing n q i with
  | zero => omega
  | succ r ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [build,build]
      apply same (v _ 0) l
      intro k p u
      unfold duration Job.duration at p
      exact ih _ _ _ u (by omega) (by omega)

theorem installed (v : Valid f) (n : Nat) : LeftEq (supply f n) (load (f n) (supply f (n+1))) := by
  intro i l
  rw [supply,if_pos l,build]
  apply same (v _ 0) l
  intro k p q
  rw [supply,if_pos q]
  unfold duration Job.duration at p
  exact stable v _ _ _ _ q (by omega) (by omega)

theorem At.ready (p : At x s (supply f n)) (v : Valid f) :
    At x s (load (f n) (supply f (n+1))) :=
  ⟨fun i l => (p.1 _ l).trans (installed v n i l),p.2⟩

theorem At.after (p : At x s (supply f n)) (v : Valid f) (k : Nat) :
    At (run x (visits f n k)) (state f n s k) (supply f (n+k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [visits,run_add,state]
    exact (ih.ready v).advance (v _ _)

theorem returnedAt (v : Valid f) (s : State) (k : Nat) :
    At (run (row f s) (visits f 0 k)) (state f 0 s k) (supply f k) := by
  simpa only [Nat.zero_add] using (initial (supply f 0) s).after v k

theorem intervention (v : Valid f) (s r : State) (k m : Nat) :
    let x := run (row f s) (visits f 0 k)
    At (run (edit x r) (visits f k m)) (state f k r m) (supply f (k+m)) :=
  ((returnedAt v s k).editable r).after v m

theorem shift (r : Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k i : Nat) (l : n≤i) : build f (i+p) k=build f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 i l,show i+p+1=i+1+p by omega,ih _ (by omega)]
  funext j
  rw [supply,supply,g _ n (by omega)]

theorem later (f : Feed) (n p : Nat) :
    visits f 0 n+p≤visits f 0 (n+p) := by
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    rw [Nat.add_succ,Nat.add_succ,visits]
    unfold duration
    omega

theorem At.mark {y : Row} (h : At x s y) : x 0=true := by
  have z := h.word 0 (by decide)
  exact z.symm.trans ((by decide : ∀s : State,(bits s).testBit 0=true) s)

theorem exterior (v : Valid f) (r : Repeats f n p) :
    ∃ a d, 0<d ∧ a+d≤2^(2*visits f 0 (n+p)) ∧ Birch.Exterior (supply f 0) a d := by
  have h := r.1
  have l := later f n p
  let t := visits f 0 (n+p)
  let b := visits f 0 n
  have e : b+(t-b)=t := by unfold t b;omega
  have g : Birch.Returns (row f 0) b (t-b) := by
    intro i hi
    rw [e]
    have u := returnedAt v 0 (n+p)
    have w := returnedAt v 0 n
    by_cases z : i=0
    · subst i
      exact u.mark.trans w.mark.symm
    rw [shift r] at u
    exact (u.base _ (by omega)).trans (w.base _ (by omega)).symm
  obtain ⟨a,d,m,u,w⟩ := g.exterior (by unfold t b;omega)
  rw [e] at u
  refine ⟨a,d,m,u,fun k => ?_⟩
  have q := w k
  rwa [row,seed,seed,if_pos (by omega),if_pos (by omega)] at q

end Rule30.Grid.Revisit.Quart.Raw
