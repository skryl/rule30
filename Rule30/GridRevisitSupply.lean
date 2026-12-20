import Rule30.GridRevisitStation
import Rule30.HiddenTileHollySupply

/-!
Each instruction uses a finite new prefix of the western row.
The prescribed jobs may continue forever. The same installation
works for all choices of the initial bit.
-/
namespace Rule30.Grid.Revisit.Threshold
open HiddenTile Holly Home
open Fir (view)

private theorem flightSame {x y : Row} {i : Int} (n : Nat) (f : Holly.Map) (l : i<0)
    (h : ∀k, i+17769+9*↑n≤k → k<0 → x k=y k) :
    issue n f x i=issue n f y i := by
  rw [issue,issue,Launch,Launch]
  apply batchSame send outgoing l
  intro j p _
  change i+19*↑(25:Nat)≤j at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a _
    rw [view,view]
    apply armSame n
    intro u c d
    apply batchSame land incoming d
    intro v e g
    change u+19*↑(7:Nat)≤v at e
    apply loadSame (operations (control f)) g
    rw [operations.cost]
    intro k r s
    exact h _ (by omega) s
  rfl

theorem Job.same {x y : Row} {i : Int} {a : Job} (z : a.valid)
    (h : ∀k, i+↑a.duration≤k → k<0 → x k=y k) :
    a.load x i=a.load y i := by
  rw [Job.load,Job.load]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j p _
    rw [Job.beam,Job.beam]
    split
    · apply Birch.sameUnder _ _ _ _ (by unfold Job.port;omega)
      intro k q _
      rw [Job.pad,Job.pad,Adapter.east,Adapter.east,Adapter.install,Adapter.install]
      split
      · apply Birch.sameUnder _ _ _ _ (by omega)
        intro t u g
        rw [view,view]
        apply flightSame _ _ (by omega)
        intro r b c
        have := (Job.limits z).2.1
        unfold Job.duration at h
        exact h _ (by omega) c
      rfl
    rfl
  rfl

abbrev Feed := Nat → Job

def Valid (f : Feed) := ∀n, (f n).valid

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | r+1 => (f n).load (build f (n+1) r)

def supply (f : Feed) (n : Nat) : Row := fun i =>
  if i<0 then build f n ((-i).toNat/12000+1) i else false

def seed (f : Feed) (b : Bool) : Row := fun i =>
  if i=0 then b else supply f 0 i

def visits (f : Feed) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => visits f n k+(f (n+k)).duration

def state (f : Feed) (n : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => (f (n+k)).step (state f n b k)

variable {x : Row} {f : Feed} {n : Nat} {b : Bool}

theorem stable (v : Valid f) (n r s : Nat) (i : Int) (l : i<0)
    (a : -i≤12000*↑r) (c : -i≤12000*↑s) : build f n r i=build f n s i := by
  induction r generalizing n s i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [build,build]
      apply Job.same (v _)
      intro k p q
      unfold Job.duration at p
      exact ih _ _ _ q (by omega) (by omega)

theorem installed (v : Valid f) (n : Nat) (i : Int) (l : i<0) :
    supply f n i=(f n).load (supply f (n+1)) i := by
  rw [supply,if_pos l,build]
  apply Job.same (v _)
  intro k p q
  rw [supply,if_pos q]
  unfold Job.duration at p
  exact stable v _ _ _ _ q (by omega) (by omega)

theorem initial (f : Feed) (b : Bool) : At (seed f b) b (supply f 0) :=
  ⟨by simp [seed],fun _ hi => if_neg (by omega)⟩

theorem At.ready (p : At x b (supply f n)) (v : Valid f) :
    At x b ((f n).load (supply f (n+1))) :=
  ⟨p.bit,fun i hi => (p.west i hi).trans (installed v n i hi)⟩

theorem At.after (p : At x b (supply f n)) (v : Valid f) (k : Nat) :
    At (run x (visits f n k)) (state f n b k) (supply f (n+k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [visits,run_add,state]
    exact (ih.ready v).advance (v _)

theorem At.causal (p : At x b (supply f n)) (v : Valid f) (k : Nat) (u : Bool) :
    let a := f n
    let hit := Register.set (run x (69+a.cut)) a.port u
    run hit (12022+10*a.length+visits f (n+1) k) 0=state f (n+1) (a.out u) k := by
  dsimp only
  rw [run_add]
  exact (((p.ready v).replace (v _) u).after v k).bit

theorem executed (v : Valid f) (b : Bool) (k : Nat) :
    run (seed f b) (visits f 0 k) 0=state f 0 b k := ((initial f b).after v k).bit

end Rule30.Grid.Revisit.Threshold
