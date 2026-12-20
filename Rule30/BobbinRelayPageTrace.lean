import Rule30.BobbinRelayPageOrbit

/-!
The address, complements, and both operands of each repeated NAND
occupy raw sites on the selected trajectory. This proof applies
unchanged to a diagnostic copy selecting the opposite page.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Ivy.Fifo (Word)
open Quad.Command.BobbinStation.Bank
open Fold.Source (stages)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def Live (x : Row) (s : Program) (r : Bool) := Serial.Loaded x (tables s) (code r)
def cell (x : Row) (k : Nat) (j : Int) := run x (period*k) j
def sample (x : Row) (z : Finite.Point) := cell x z.1 z.2
def points (k : Nat) : Nat → List Finite.Point
  | 0 => [(one k+2,4)]
  | n+1 => (one k+2,7)::(one k+3,7)::(one (k+1),7)::points (k+1) n
def schedule (n : Nat) := (one 0,7)::points 0 n

variable {s : Program} {r z h v : Bool} {x : Row} {k n : Nat}

theorem absolute (x : Row) (a : Finite.Point) :
    sample (run x 5525) a=run x (Finite.clock a.1) a.2 := by
  rw [sample,cell,←run_add];rfl

theorem count (n : Nat) : (schedule n).length=3*n+2 := by
  have z (k : Nat) : (points k n).length=3*n+1 := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => simp [points,ih];omega
  simp [schedule,z]

private theorem timing (k n : Nat) :
    (∀a∈points k n,one k<a.1) ∧ (points k n).Pairwise Finite.before := by
  induction n generalizing k with
  | zero => simp [points]
  | succ n ih =>
    obtain ⟨u,e⟩ := ih (k+1)
    simp only [points,List.pairwise_cons,e,and_true,forall_eq_or_imp,List.mem_cons]
    unfold Finite.before one
    unfold one at u
    repeat' apply And.intro
    all_goals first | omega | (intro a h;have := u a h;omega)

theorem sorted (n : Nat) : (schedule n).Pairwise Finite.before := by
  rw [schedule,List.pairwise_cons]
  exact timing 0 n

theorem stored (g : Live x s r) (l : k≤(tables s).length) :
    cell x k 4=address (register s r k) ∧ cell x k 6=held (register s r k) ∧
      cell x k 7=output (register s r k) :=
  Serial.Loaded.stored g l

theorem shown (g : Live x s r) (l : k≤(tables s).length)
    {a : Bool} (f : register s r k=triple a h v) :
    cell x k 4=a ∧ cell x k 6=h ∧ cell x k 7=v := by
  have b := stored g l
  rw [f,(pins _ _ _).1,(pins _ _ _).2.1,(pins _ _ _).2.2] at b
  exact b

theorem leading (g : Live x s r) :
    cell x 1 4=r ∧ cell x 1 7=select r s.a ∧
      cell x 2 7=(!(cell x 1 7 && select r s.b)) := by
  have a := shown g (by rw [length];omega) (argument s r)
  have b := shown g (by rw [length];unfold one;omega) (heads s r (Nat.zero_le _)).1
  have e : total s r 0=initial s r := by simp [total,Finite.total]
  rw [a.2.2]
  rw [e] at b
  exact ⟨a.1,rfl,b.2.2⟩

theorem check (g : Live x s r) (l : k≤s.data.length) :
    cell x (one k) 4=r ∧ cell x (one k+1) 4=(!r) ∧
    cell x (one k) 7=(!total s r k) ∧ cell x (one k+1) 6=cell x (one k) 7 := by
  have a := shown g (by rw [length];unfold one;omega) (heads s r l).1
  have b := shown g (by rw [length];unfold one;omega) (heads s r l).2
  exact ⟨a.1,b.1,a.2.2,b.2.1.trans a.2.2.symm⟩

theorem step (g : Live x s r) (l : k<s.data.length) :
    let i := one k
    cell x (i+2) 4=r ∧ cell x (i+2) 6=cell x i 7 ∧
    cell x (i+2) 7=(!select r s.data[k]) ∧
    cell x (i+3) 7=(!(cell x (i+2) 6 && cell x (i+2) 7)) ∧
    cell x (one (k+1)) 7=(!cell x (i+3) 7) := by
  have a := shown g (by rw [length];unfold one;omega) (data s r l).1
  have b := shown g (by rw [length];unfold one;omega) (data s r l).2
  have u := check g (Nat.le_of_lt l)
  have c := check g (k:=k+1) (by omega)
  refine ⟨a.1,a.2.1.trans u.2.2.1.symm,a.2.2,?_,c.2.2.1.trans (congrArg Bool.not b.2.2.symm)⟩
  rw [a.2.1,a.2.2,b.2.2,next s r l];simp

theorem finishedBit (g : Live x s r) :
    cell x (one s.data.length+2) 4=total s r s.data.length := by
  have a := (stored g (Nat.le_refl _)).1
  rw [terminal,length] at a
  rw [show one s.data.length+2=4*s.data.length+4 by unfold one;omega,a]
  cases total s r s.data.length <;> rfl

private theorem suffix (g : Live x s r) (ds : List Cell) (e : s.data.drop k=ds) (l : k≤s.data.length) :
    (points k ds.length).map (sample x)=stages (total s r k) (ds.map (select r)) := by
  induction ds generalizing k with
  | nil =>
    have a : k=s.data.length := by
      have h := congrArg List.length e
      rw [List.length_drop,List.length_nil] at h
      omega
    rw [a,List.length_nil,points,List.map_cons,List.map_nil,List.map_nil,stages]
    exact congrArg (fun v => [v]) (finishedBit g)
  | cons d ds ih =>
    have u : k<s.data.length := by
      have h := congrArg List.length e
      rw [List.length_drop,List.length_cons] at h
      omega
    rw [List.drop_eq_getElem_cons u,List.cons.injEq] at e
    have a := shown g (by rw [length];unfold one;omega) (data s r u).1
    have b := shown g (by rw [length];unfold one;omega) (data s r u).2
    have c := check g (k:=k+1) (by omega)
    rw [List.length_cons,points,List.map_cons,List.map_cons,List.map_cons,
      ih e.2 (by omega),List.map_cons,stages]
    simp only [sample,a.2.2,b.2.2,c.2.2.1,next s r u,e.1]

theorem allGates (g : Live x s r) :
    (schedule s.data.length).map (sample x)=
      Fifo.Action.answers (select r s.a::select r s.b::column s r) (Array.Source.circuit (column s r).length) := by
  have a := check g (Nat.zero_le _)
  have u : total s r 0=initial s r := by simp [total,Finite.total]
  rw [schedule,List.map_cons,suffix g s.data List.drop_zero (Nat.zero_le _),Fold.Source.complete,u]
  rw [u] at a
  exact congrArg (fun b => b::stages (initial s r) (column s r)) a.2.2.1

theorem physical (s : Program) (p q : Bool) :
    let r := run (board s p q) 13 2562
    (schedule s.data.length).map (fun a => run (board s p q) (Finite.clock a.1) a.2)=
      Fifo.Action.answers (select r s.a::select r s.b::column s r)
        (Array.Source.circuit (column s r).length) := by
  dsimp only
  rw [pin]
  simpa only [Function.comp_def,show (fun a => run (board s p q) (Finite.clock a.1) a.2)=
    sample (run (board s p q) 5525) from funext fun a => (absolute _ a).symm] using
    (allGates (s:=s) (r:=p && q) (x:=run (board s p q) 5525) (entered s p q))

end Rule30.ForwardLoom.Bobbin.Relay.Pages
