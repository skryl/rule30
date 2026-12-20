import Rule30.GridRevisitQuartStation
import Rule30.GridRevisitSupply

/-! One instruction stream for all four register values. Each new
return restores the whole western continuation, including the next
independent word and the next operation table. -/
namespace Rule30.Grid.Revisit.Quart
open HiddenTile Holly Home
open Fir (view)
open Routing.Op (LeftEq)

variable {x y : Row} {i : Int} {s : State} {a : Job}

theorem Job.same (z : a.legal s) (l : i<0)
    (h : ∀k, i+↑a.duration≤k → k<0 → x k=y k) :
    a.load x i=a.load y i := by
  rw [Job.load,Job.load,send,send,Launch,Launch]
  apply batchSame Home.send outgoing l
  intro j p _
  change i+19*↑(25:Nat)≤j at p
  rw [Home.cold,Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t b _
    rw [view,view,lower,lower]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro u c _
      rw [view,view,beam,beam]
      split
      · apply Birch.sameUnder _ _ _ _ (by unfold port;omega)
        intro r e _
        rw [view,view,receive,receive]
        split
        · apply Birch.sameUnder _ _ _ _ (by omega)
          intro v f g
          rw [view,view]
          apply Threshold.flightSame _ _ (by omega)
          intro k m n
          have := (Job.geometry z).2.1
          unfold Job.point at this
          unfold Job.duration Job.landing at h
          exact h _ (by omega) n
        rfl
      rfl
    rfl
  rfl

abbrev Feed := Nat → Job
def Valid (f : Feed) := ∀n, ∀s, (f n).legal s

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | r+1 => (f n).load (build f (n+1) r)

def supply (f : Feed) (n : Nat) : Row := fun i =>
  if i<0 then build f n ((-i).toNat/12000+1) i else false

def seed (f : Feed) (s : State) := Holly.pack (supply f 0) (Quart.entry s)

def visits (f : Feed) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => visits f n k+(f (n+k)).duration

def state (f : Feed) (n : Nat) (s : State) : Nat → State
  | 0 => s
  | k+1 => (f (n+k)).step (state f n s k)

variable {f : Feed} {n : Nat}

theorem stable (v : Valid f) (n r q : Nat) (i : Int) (l : i<0)
    (b : -i≤12000*↑r) (c : -i≤12000*↑q) : build f n r i=build f n q i := by
  induction r generalizing n q i with
  | zero => omega
  | succ r ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [build,build]
      apply Job.same (v _ 0) l
      intro k p u
      unfold Job.duration at p
      exact ih _ _ _ u (by omega) (by omega)

theorem installed (v : Valid f) (n : Nat) : LeftEq (supply f n) ((f n).load (supply f (n+1))) := by
  intro i l
  rw [supply,if_pos l,build]
  apply Job.same (v _ 0) l
  intro k p q
  rw [supply,if_pos q]
  unfold Job.duration at p
  exact stable v _ _ _ _ q (by omega) (by omega)

theorem At.ready (p : At x s (supply f n)) (v : Valid f) :
    At x s ((f n).load (supply f (n+1))) :=
  ⟨fun i l => (p.1 _ l).trans (installed v n i l),p.2⟩

theorem At.after (p : At x s (supply f n)) (v : Valid f) (k : Nat) :
    At (run x (visits f n k)) (state f n s k) (supply f (n+k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [visits,run_add,state]
    exact (ih.ready v).advance (v _ _)

theorem executed (v : Valid f) (s : State) (k : Nat) :
    let x := run (seed f s) (visits f 0 k)
    x 4=(state f 0 s k).val.testBit 1 ∧ x 7=(state f 0 s k).val.testBit 0 :=
  ((initial (supply f 0) s).after v k).bits

end Rule30.Grid.Revisit.Quart
