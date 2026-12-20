import Rule30.HiddenFollowPhaseTapCore

/-!
A pair of identical instructions returns the sampled cell after
exactly 1776 ticks on either branch. The western side can be an
infinite periodic supply. All translated returns obey the same
one-cell reassignment law.
-/
namespace Rule30.HiddenFollow.Phase.Tap
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def Supply (x : Row) (j : Int) (p : Nat) :=
  ∀ n, Cold x j p (List.replicate n true)

def Ready (x : Row) (j : Int) (d : Bool) := Core x j d ∧ Supply x j 531

variable {x : Row} {j : Int} {s : State} {d : Bool} {p q t : Nat}

theorem Supply.head (h : Supply x j p) :
    Strip x (j-↑(span true)) (span true) (body true p) := by
  have e := h 1
  rw [List.replicate_succ,Cold] at e
  exact e.1

theorem Supply.tail (h : Supply x j p) :
    Supply x (j-↑(span true)) (p+13) := by
  intro n
  have e := h (n+1)
  rw [List.replicate_succ,Cold] at e
  exact e.2

theorem Supply.wait (h : Supply x j p) (e : ∀ i<t, Border (frame x i) j (p+i))
    (l : (p+t)%34=q%34) : Supply (frame x t) j q :=
  fun n => ((h n).wait e).rephase l

theorem Supply.arrive (r : Supply x j s.phase) (h : s.On x j) :
    Ready (frame x (start s+1)) (j-↑(span true)) (value s) := by
  have e := route h r.head (Phase.verified s true)
  refine ⟨enter h r.head,r.tail.wait ?_ ?_⟩
  · have v : start s+1≤s.cost true := by cases s <;> decide
    exact fun i l => e.2 i (by omega)
  cases s <;> decide

theorem Supply.step (r : Supply x j s.phase) (h : s.On x j) :
    (s.next true).On (frame x (s.cost true)) (j-↑(span true)) ∧
    Supply (frame x (s.cost true)) (j-↑(span true)) (s.next true).phase := by
  obtain ⟨u,w⟩ := route h r.head (Phase.verified s true)
  exact ⟨u,r.tail.wait w (s.cycle true)⟩

theorem Ready.raw (h : Ready x j d) : x (j+519)=d := h.1.raw

theorem Ready.write (h : Ready x j d) (b : Bool) :
    Ready (put x (j+519) b) j b := by
  refine ⟨h.1.write b,fun n => (h.2 n).congr ?_⟩
  intro i l
  rw [put,if_neg (by omega)]

theorem Ready.next (h : Ready x j d) :
    Ready (frame x 1776) (j-2388) d := by
  obtain ⟨u,w⟩ := h.1.exit
  have y : Supply (frame x (delay d)) j (out d).phase :=
    h.2.wait w (by cases d <;> decide)
  obtain ⟨a,b⟩ := y.step u
  have z := b.arrive a
  have v : value ((out d).next true)=d := by cases d <;> decide
  have c : delay d+(out d).cost true+(start ((out d).next true)+1)=1776 := by
    cases d <;> decide
  rw [v,←Ruler.add,←Ruler.add,←Nat.add_assoc,c,show span true=1194 by rfl,
    show j-↑(1194:Nat)-↑(1194:Nat)=j-2388 by omega] at z
  exact z

theorem Ready.repeat (h : Ready x j d) (n : Nat) :
    Ready (frame x (1776*n)) (j-2388*↑n) d := by
  induction n with
  | zero => simpa [Ruler.origin]
  | succ n ih =>
    rw [show 1776*(n+1)=1776*n+1776 by omega,Ruler.add,
      show j-2388*↑(n+1:Nat)=j-2388*↑n-2388 by omega]
    exact ih.next

theorem Ready.read (h : Ready x j d) (n : Nat) :
    run x (1776*n) (j+519-612*↑n)=d := by
  have z := (h.repeat n).raw
  rwa [frame,show j-2388*(n:Int)+519+↑(1776*n:Nat)=j+519-612*↑n by omega] at z

end Rule30.HiddenFollow.Phase.Tap
