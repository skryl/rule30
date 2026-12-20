import Rule30.GridRevisitPhaseDelayLatchRaise

/-!
A raw OR witness for every two-bit register on the unmodified
orbit. In a diagnostic run, writing one cell on any visit forces
the chosen value at every subsequent designated copy.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Gate
open HiddenFollow.Phase
open Wheel (Edge Lane)
open HiddenTile.Relay (put)
open HiddenTile.Fir (view view_run)
open Ruler (frame)

def assign (i : Fin 4) (d : Bool) : Fin 4 := if d then if i=0 then 2 else i else 0
def date (n : Nat) := 488+1776*n
def point (j : Int) (n : Nat) := j-171-612*↑n

variable {x : Row} {j : Int} {i : Fin 4}

theorem assigned : ∀i d,bit (assign i d)=d := by decide

theorem Live.step (h : Live x j i) :
    Live (frame x 1776) (j-2388) i := by
  have e := h.1.go (h.2 2)
  have q : ∀u : Fin 4,
      finish (Lane.a.state u) (List.replicate 2 true)=Lane.a.state u ∧
      Lane.a.offset u+elapsed (Lane.a.state u) (List.replicate 2 true)=1776+Lane.a.offset u :=
    by decide
  rw [show distance (List.replicate 2 true)=2388 by rfl,(q i).1,(q i).2,
    show j-↑(2388:Nat)=j-2388 by omega] at e
  have s := h.2.tail.tail
  rw [show j-↑(span true)-↑(span true)=j-2388 by rw [show span true=1194 by rfl];omega] at s
  exact restore e s (by decide)

theorem Live.later (h : Live x j i) (n : Nat) :
    Live (frame x (1776*n)) (j-2388*↑n) i := by
  induction n with
  | zero => simpa [Ruler.origin]
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,show j-2388*↑(n+1:Nat)=j-2388*↑n-2388 by omega]
    exact ih.step

theorem Live.trace (h : Live x j i) (n : Nat) :
    Pin (frame x (date n)) (j-1194-2388*↑n) i := by
  have y := (h.later n).pin
  rwa [←Ruler.add,show 1776*n+488=date n by unfold date;omega,
    show j-2388*↑n-1194=j-1194-2388*↑n by omega] at y

theorem Live.read (h : Live x j i) (n : Nat) :
    run x (date n) (point j n)=(i.val.testBit 0 || i.val.testBit 1) := by
  have z := (h.trace n).raw
  rwa [frame,show j-1194-2388*↑n+535+↑(date n)=point j n by unfold date point;omega] at z

theorem Live.write (h : Live x j i) (d : Bool) :
    let y := put (frame x 488) (j-1194+535) d
    frame y 1776 (j-1194-2388+535)=d ∧
    Live (frame y 3064) (j-1194-3582) (assign i d) := by
  cases d
  · have e := h.pin.reset
    have z := e.pin.raw
    rw [←Ruler.add,show j-1194-1194-1194=j-1194-2388 by omega] at z
    have g := e.step
    rw [←Ruler.add,show j-1194-1194-2388=j-1194-3582 by omega] at g
    exact ⟨z,g⟩
  by_cases u : i=0
  · subst i
    exact ⟨h.pin.high,h.pin.set⟩
  have b : bit i=true := (by decide : ∀v : Fin 4,v≠0 → bit v=true) i u
  have q : put (frame x 488) (j-1194+535) true=frame x 488 := by
    funext r
    rw [put]
    split
    · subst r;exact (h.pin.raw.trans b).symm
    rfl
  dsimp only
  rw [q,←Ruler.add,←Ruler.add,assign,if_pos rfl,if_neg u]
  have z := h.step.pin.raw
  rw [←Ruler.add,show j-2388-1194=j-1194-2388 by omega] at z
  have g := h.step.step
  rw [←Ruler.add,show j-2388-2388=j-1194-3582 by omega] at g
  exact ⟨z.trans b,g⟩

theorem Live.after (h : Live x j i) (d : Bool) (m : Nat) :
    frame (put (frame x 488) (j-1194+535) d) (1776*(m+1))
      (j-1194-2388*↑(m+1:Nat)+535)=d := by
  cases m with
  | zero =>
    rw [show j-1194-2388*↑(0+1:Nat)+535=j-1194-2388+535 by omega]
    exact (h.write d).1
  | succ m =>
    have e := ((h.write d).2.trace m).raw
    rwa [←Ruler.add,show 3064+date m=1776*(m+1+1) by unfold date;omega,
      show j-1194-3582-1194-2388*↑m+535=j-1194-2388*↑(m+1+1:Nat)+535 by omega,assigned] at e

theorem Live.force (h : Live x j i) (d : Bool) (n m : Nat) :
    run (put (run x (date n)) (point j n) d) (1776*(m+1)) (point j (n+(m+1)))=d := by
  have e := (h.later n).after d m
  rw [←Ruler.add,show 1776*n+488=date n by unfold date;omega,frame,edited,view_run,view,
    show j-2388*↑n-1194+535+↑(date n)=point j n by unfold date point;omega] at e
  rwa [show ↑(date n)+(j-2388*↑n-1194-2388*↑(m+1:Nat)+535+↑(1776*(m+1):Nat))=
    point j (n+(m+1)) by unfold date point;omega] at e

theorem program (i : Fin 4) (v : List Wheel.Op) :
    Live (run (Wheel.Hold.row i v) (2647*v.length)) (-(935*↑v.length)) (Wheel.execute v i) := by
  have h := Wheel.Hold.entered i v
  exact ⟨h.1,fun n => ((Wheel.Hold.ready _ _) n).congr (fun r l => (h.2 r l).symm)⟩

theorem launch {k : Nat} {d : Bool} (h : Bridge.Arrival x j 24 .low (arrival k d))
    (s : Tap.Supply x j 24) :
    Live (frame x (1761+612*k)) (j-1194) (if d then 2 else 0) := by
  have g := h.go (s 1)
  rw [show distance (List.replicate 1 true)=1194 by rfl,
    show j-↑(1194:Nat)=j-1194 by omega,
    show arrival k d+elapsed .low (List.replicate 1 true)=
      1761+612*k+Lane.a.offset (if d then 2 else 0) by
        rw [show elapsed .low (List.replicate 1 true)=883 by rfl]
        cases d <;> simp [arrival,Lane.offset] <;> omega,
    show finish .low (List.replicate 1 true)=Lane.a.state (if d then 2 else 0) by
      cases d <;> rfl] at g
  exact restore g s.tail (by change (37+(1761+612*k))%34=30;omega)

/-- Both setter values. In the original run f and w once again
occupy independent single cells per record. -/
theorem force {f : HiddenFollow.Pair.Bits} {k : Nat} (h : First f k)
    (w : HiddenFollow.Pair.Bits) (d : Bool) (n m : Nat) :
    run (put (run (row f w) (tick k n)) (site n) d) (1776*(m+1)) (site (n+(m+1)))=d := by
  have g := launch (read (board f w) h) (tape f w)
  have e := (g.later (k+1+n)).after d m
  let p : Int := 0-1194-2388*↑(k+1+n:Nat)-1194
  rw [←Ruler.add,←Ruler.add,
    show 1761+612*k+(1776*(k+1+n)+488)=tick k n by unfold tick time;omega,
    frame,edited,view_run,view,
    show p+535+↑(tick k n)=site n by unfold p tick time site;omega] at e
  rwa [show ↑(tick k n)+(p-2388*↑(m+1:Nat)+535+↑(1776*(m+1):Nat))=
    site (n+(m+1)) by unfold p tick time site;omega] at e

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Gate
