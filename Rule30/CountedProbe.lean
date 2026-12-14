import Rule30.CountedEdit

/-!
Both the original and the edited continuation go through the same
stationary eight-site detector. There is no external correction after
the single diagnostic change.
-/
namespace Rule30.Counted
open Packet TritLatch Watched.Control.Twelve
open Watched.Gates (Op result)

variable {r y : Row} {j : Int} {w : Nat → Fin 3} {n x m k : Nat}
  {b q a c out : Bool} {g : Op}

theorem intervention (h : Staged y j (n+1) b x w) (tag : Tag x q)
    (far : 221≤j) (align : j+time (n+1) b=origin m)
    (ctrl : Controller r (time (n+1) b+216*m) 0)
    (same : Same r y (time (n+1) b+216*m))
    (accept : trit.advance (decode b (!q)) w m=stateBit out)
    (t : Nat) :
    let stop := time (n+1) b+216*m+21
    let i := signal j (n+1) b
    r i=q ∧ (pulse.fires (run (Watched.flip r i) t) ↔
      stop≤t ∧ (t-stop)%17=0 ∧ out=true) := by
  have odd : (x ^^^ 8).testBit 0=true := by rw [Nat.testBit_xor,tag.odd];rfl
  have c' : Controller (Watched.flip r (signal j (n+1) b)) (time (n+1) b+216*m) 0 := by
    intro z
    rw [Watched.flip,if_neg (by unfold signal;omega),ctrl]
  have s' : Same (Watched.flip r (signal j (n+1) b)) (Watched.flip y (signal j (n+1) b))
      (time (n+1) b+216*m) := by
    intro i hi
    rw [Watched.flip,Watched.flip,same i hi]
  exact ⟨(same _ (by unfold signal;omega)).trans (h.read tag),
    observed h.changed odd far align (h.reverse tag) c' s' accept t⟩

theorem elapsed (k n : Nat) (b : Bool) :
    time (k+(n+1)+1) b=60*(k+1)+time (n+1) b := by unfold time;omega

theorem diagnostic (h : Staged y j (k+(n+1)+1) b x w) (gate : Cargo.present x g a c)
    (far : 221≤j) (align : j+time (k+(n+1)+1) b=origin m)
    (ctrl : Controller r (time (k+(n+1)+1) b+216*m) 0)
    (same : Same r y (time (k+(n+1)+1) b+216*m))
    (accept : trit.advance (decode b (!result g a c)) w m=stateBit out) (t : Nat) :
    let u := 60*(k+1)
    let i := signal (j+u) (n+1) b
    let stop := time (n+1) b+216*m+21
    run r u i=result g a c ∧
      (pulse.fires (run (Watched.flip (run r u) i) t) ↔ stop≤t ∧ (t-stop)%17=0 ∧ out=true) := by
  have v := h.launch gate
  rw [align] at v
  have p := h.approach (Cargo.odd gate) far align v
  have e := elapsed k n b
  have ok : 60*(k+1)≤time (k+(n+1)+1) b+216*m := by omega
  have c' := follows ctrl same p ok
  have s' := same.run ok
  have eq : time (k+(n+1)+1) b+216*m-60*(k+1)=time (n+1) b+216*m := by omega
  rw [eq,Controller,reset _ (by omega)] at c'
  rw [eq] at s'
  obtain ⟨z,hz,tag⟩ := h.later gate
  exact intervention hz tag (by omega) (by omega) c' s' accept t

end Rule30.Counted
