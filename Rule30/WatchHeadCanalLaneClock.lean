import Rule30.WatchHeadCanalLaneWitness

/-! The clock is on the actual row of each branch. Both read their
raw program bit on the same unaffected part of the carrier. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Fast (Clock)
open Dock.Seed (prog goal)

variable (m n : Nat) (b : Bool)

def tape (b : Bool) := [b,false]
def head (m n : Nat) := bit m n+1

theorem skyAt (t i : Nat) :
    frame (board m n b) t (head m n+↑i)=rail t (i+1) := by
  have e (j : Int) (q : head m n≤j) : board m n b j=setup m n j := by
    rw [singleton,trial,if_neg (by unfold head at q;omega)]
  have r := enough m
  rw [Ruler.same e _ _ (by omega),head,bit,input,
    show root m n+2*↑(T m)+1+↑i=root m n+↑(2*T m+(i+1):Nat) by omega,
    (surface m n).frame,body,if_neg (by omega)]
  exact railEq rfl (by omega)

theorem header (i : Int) (q : head m n≤i) :
    frame (board m n b) (P m) i=board m n b i := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=head m n+↑k := ⟨(i-head m n).toNat,by omega⟩
  rw [skyAt,←Ruler.origin (board m n b),skyAt]
  exact railEq (by unfold P span;omega) rfl

def sender : Clock where
  x := board m n b
  d := head m n
  P := P m
  E := launch 0 (tape b)
  B := fun j => witness (site n) (head m n) (P m*2^j)
  H := header m n b
  L := witnessAt (bottom m n b) _ m

theorem loaded : (sender m n b).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length => rail 17 (i.val+2))=
      Fast.raw prog := by decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  change frame (board m n b) (P m-1) (head m n+1+↑i.val)=_
  rw [show head m n+1+↑i.val=head m n+↑(i.val+1:Nat) by omega,skyAt]
  exact railEq (by unfold P span;omega) rfl

theorem observed : Dock.Seed.marked (tape b) ↔
    ∃ i, (sender m n b).RawReport (Fast.shape prog) 1 i 0 :=
  (sender m n b).rawObserver (p:=goal) (w:=tape b) (loaded m n b) rfl

theorem seedHigh : High (sender m n true).x (root m n) 0 seed := surface m n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
