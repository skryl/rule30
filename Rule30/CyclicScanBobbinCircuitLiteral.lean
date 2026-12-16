import Rule30.CyclicScanBobbinCircuitRunout

/-! Every generated bit occupies a single literal site at a predetermined offset in a 15-cell output record. The raw word at launch has no other high sites and rule phase zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type} {σ : ι → Bool} {x : Board ι} {k : Nat} {b : Bool}

def ready (r : Digit) (s : Bool) := shell r ++ interim s s ++ close r

theorem beforeRoute (h : Runs k (values σ x) (pulse b)) (r : Digit) :
    Runs (k+2) (values σ (route k r x)) (ready r b) := by
  have a : Runs (k+2) (values σ (Gate.both.install k x x)) (interim b b) := by
    have g : Runs 1 (Gate.both.apply (pulse b) (pulse b)) (pattern b b) :=
      Runs.step (Gate.both.starts b b)
    exact (wires Gate.both.plan h h).chain (g.chain (Runs.step (blend b b)))
  rw [route,values.append,values.append]
  exact ((fixed.produces σ _ _).append a).append (fixed.produces σ _ _)

def pending (r : Digit) : Word → Tape
  | [] => []
  | s::v => ready r s ++ pending (r+1) v

theorem poised (σ : ι → Bool) (r : Digit) (gs : Program ι) (h : depth gs≤k) :
    Runs (3*k+2) (values σ (rows k r gs)) (pending r (evaluate σ gs)) := by
  induction gs generalizing r with
  | nil => exact Runs.neutral _
  | cons g gs ih =>
    rw [depth] at h
    rw [rows,values.append,evaluate,List.map_cons,pending]
    exact (beforeRoute (g.correct σ (k:=k) (by omega)) _).append (ih _ (by omega))

theorem beforeLaunch (σ : ι → Bool) (gs : Program ι) :
    read (seed σ gs) (stamp (seed σ gs) (3*depth gs+2)) =
      ⟨0,pending 0 (evaluate σ gs) ++ List.replicate (gs.length%5) 3⟩ := by
  rw [seed,compile,code]
  apply actual
  rw [values.append]
  exact (poised σ _ _ (Nat.le_refl _)).append (fixed.produces σ _ _)

def mark (r : Digit) := (r.val+2)%5+3

def record (r : Digit) (s : Bool) : Word :=
  List.replicate (mark r) false ++ [s] ++ List.replicate (14-mark r) false

theorem birthRecord (r : Digit) (s : Bool) : children (ready r s)=record r s := by
  decide +revert +kernel

def records (r : Digit) : Word → Word
  | [] => []
  | s::v => record r s ++ records (r+1) v

def literal (v : Word) := records 0 v ++ List.replicate (v.length%5) false

theorem recordWidth (r : Digit) (s : Bool) : (record r s).length=15 := by
  rw [record,List.length_append,List.length_append,List.length_replicate,
    List.length_replicate,List.length_singleton,mark]
  omega

theorem recordsWidth (r : Digit) (v : Word) : (records r v).length=15*v.length := by
  induction v generalizing r with
  | nil => rfl
  | cons s v ih =>
    rw [records,List.length_append,recordWidth,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem literalWidth (v : Word) : (literal v).length=15*v.length+v.length%5 := by
  rw [literal,List.length_append,recordsWidth,List.length_replicate]

theorem folded (r : Digit) (v : Word) : children (pending r v)=records r v := by
  induction v generalizing r with
  | nil => rfl
  | cons s v ih =>
    rw [pending,children,List.flatMap_append,←children,←children,birthRecord,ih,records]

theorem trailing (m : Nat) : children (List.replicate m 3)=List.replicate m false := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',children,List.flatMap_append,←children,ih,List.replicate_succ']
    rfl

theorem written (σ : ι → Bool) (gs : Program ι) :
    line source (seed σ gs) (launch σ gs)=literal (evaluate σ gs) := by
  rw [launch,rounds,show 3*depth gs+3=3*depth gs+2+1 from rfl,stamp,produced,beforeLaunch]
  change children (pending 0 (evaluate σ gs) ++ List.replicate (gs.length%5) 3)=_
  rw [children,List.flatMap_append,←children,←children,folded,trailing,literal,evaluate,
    List.length_map]

theorem launchPhase (σ : ι → Bool) (gs : Program ι) : phase (launch σ gs)=0 := by
  have h := timing σ gs
  rw [nextDate,stamp,←launch,written,literalWidth,evaluate,List.length_map] at h
  have d := congrArg Fin.val h
  change (launch σ gs + (15*gs.length+gs.length%5))%5=gs.length%5 at d
  apply Fin.ext
  change launch σ gs%5=0
  omega

theorem fromLaunch (σ : ι → Bool) (gs : Program ι) (k : Nat) :
    line source (seed σ gs) (launch σ gs+k)=line source (literal (evaluate σ gs)) k := by
  simpa only [Nat.zero_add] using
    follows (d:=0) (y:=literal (evaluate σ gs)) (launchPhase σ gs) (written σ gs) k

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
