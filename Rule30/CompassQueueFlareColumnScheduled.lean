import Rule30.CompassQueueFlareColumnFocus
import Rule30.CompassQueueFlareFocusSchedule

/-! At any specified live Queue launch the physical letter controls
the two-tick detector. Its edit at the opening reverses the verdict.
The initial row is parameterized by the index and exact elapsed time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Pulse (Word)
open CTS (Program)
open Focus.Path (start duration cell live elapsed state code)

theorem ready {x : Row} {b : Bool} {n : Nat}
    (h : Key.Open x n b) (l : 10 ≤ n) : Armed x (site (n-10)) := by
  have q : ∀ i<site (n-10)+4, x i=bit (47+(i-site (n-10))) := by
    intro i hi
    rw [Key.base h _ (by unfold Key.address gate site at *;omega)]
    exact same (by unfold Key.address gate site;omega)
  refine ⟨fun i u => q i (by omega),?_⟩
  rw [Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,
    Center.Reverse.word,Center.Reverse.word]
  have c (i : Int) (w : i<4) : x (site (n-10)+i)=bit (47+i) := by
    rw [q _ (by omega),show site (n-10)+i-site (n-10)=i by omega]
  rw [q _ (by omega),Int.sub_self, c _ (by decide)]
  rw [show site (n-10)+1+1=site (n-10)+2 by omega,
    show site (n-10)+2+1=site (n-10)+3 by omega,c _ (by decide),c _ (by decide)]
  decide

variable {p : Program} {w : Word} {k n : Nat}

theorem scheduled (a : live p w k) (e : elapsed p w k=n) :
    let x := Focus.Path.start p w k n
    let t := Focus.Path.duration p n
    let y := Copy.flip (run x t) (Focus.Path.cell p n)
    (detects x ↔ (Focus.Path.state p w k).tape.head?=some true) ∧
    ((Focus.Path.state p w k).tape.head?=some true → initialPair x (313+209*t)) ∧
    (detects y ↔ ¬detects x) := by
  have o := Focus.opening (Focus.age (Focus.Path.seed p) (launch 0 w)) n (3*k)
  have h : Armed (Focus.Path.start p w k n) (site 0) := prepared o
  have v := Key.preserved o
    (y:=Copy.flip (run (Focus.Path.start p w k n) (Focus.Path.duration p n)) (Focus.Path.cell p n))
    (fun i l => by rw [Copy.flip,if_neg (show i≠Focus.Path.cell p n from Int.ne_of_lt l)];rfl)
  obtain ⟨_,_,r,f,u⟩ := Focus.Path.result a e
  dsimp only
  rw [equivalence h,time h,equivalence (ready v (by unfold Focus.station;omega))]
  refine ⟨r,fun g => ?_,u⟩
  rw [show 313+209*Focus.Path.duration p n+2=315+209*Focus.Path.duration p n by omega]
  exact f g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
