import Rule30.CompassQueueFlareGrowthLanguage
import Rule30.ForwardLoomSwitchBlock

/-! One command per input bit, in a fixed permutation depending
only on the length. The controller sees no source trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Wires
open Pulse (Word)
open Classify (Seen test)
open ForwardLoom.Switch (Command State applyTo)

def lane (m j : Nat) : Word → Word
  | [] => []
  | b::w => if j%4=m then b::lane m (j+1) w else lane m (j+1) w

theorem high (m j : Nat) (w : Word) : true ∈ lane m j w ↔ Seen m j w := by
  induction w generalizing j with
  | nil => simp [Seen,lane]
  | cons b w ih =>
    by_cases e : j%4=m <;> simp [lane,Seen,e,ih,eq_comm]

theorem used (j : Nat) (w : Word) :
    (lane 0 j w).length+(lane 1 j w).length+(lane 2 j w).length+(lane 3 j w).length=w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    have z := ih (j+1)
    rcases show j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 by omega with e|e|e|e <;>
      simp [lane,e] <;> omega

def scan (f : Command) (v : Word) : List Command := v.map (fun a => if a then f else id)

theorem sweep (f : Command) (h : ∀ s,f (f s)=f s) (s : ForwardLoom.Switch.State) (v : Word) :
    (scan f v).foldl applyTo s=if true∈v then f s else s := by
  induction v generalizing s with
  | nil => simp [scan]
  | cons a v ih =>
    simp only [scan,List.map_cons,List.foldl_cons]
    unfold scan at ih
    rw [ih]
    cases a <;> simp [applyTo,h]

def flagA : Command
  | .first => .first
  | _ => .second

def flagB : Command
  | .third => .third
  | _ => .first

def raise : Command := fun _ => .first

def a (n : Nat) : Command :=
  if n%4=0 then flagA else if n%4=2 then id else raise

def b (n : Nat) : Command :=
  if n%4=0 then flagB else if n%4=1 then id else raise

theorem stableA (n : Nat) (s : ForwardLoom.Switch.State) : a n (a n s)=a n s := by
  unfold a
  split
  · cases s <;> rfl
  split <;> rfl

theorem stableB (n : Nat) (s : ForwardLoom.Switch.State) : b n (b n s)=b n s := by
  unfold b
  split
  · cases s <;> rfl
  split <;> rfl

def commands (w : Word) :=
  scan (a w.length) (lane 0 0 w) ++ scan (b w.length) (lane 1 0 w) ++
  scan id (lane 2 0 w) ++ scan raise (lane 3 0 w)

theorem size (w : Word) : (commands w).length=w.length := by
  simpa [commands,scan,Nat.add_assoc] using used 0 w

theorem choice (w : Word) :
    (commands w).foldl applyTo .third=.first ↔ test w := by
  rw [commands,List.foldl_append,List.foldl_append,List.foldl_append,
    sweep _ (stableA _),sweep _ (stableB _),sweep id (fun _ => rfl),
    sweep raise (fun _ => rfl)]
  by_cases d : true∈lane 3 0 w
  · simp [d,raise,test,(high 3 0 w).mp d]
  have g := mt (high 3 0 w).mpr d
  rw [if_neg d]
  simp only [id_eq,ite_self]
  unfold test
  rw [←high 0,←high 1]
  rcases show w.length%4=0 ∨ w.length%4=1 ∨ w.length%4=2 ∨ w.length%4=3 by omega with e|e|e|e <;>
    by_cases p : true∈lane 0 0 w <;> by_cases q : true∈lane 1 0 w <;>
    simp [g,e,p,q,a,b,flagA,flagB,raise]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Wires
