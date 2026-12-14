import Rule30.TransitInstructionScript

/-!
Arbitrarily long finite programs of gate selectors on a single orbit.
The selected phase itself is a finite seed. Programs operate at distinct
receivers and the two affine constants are supplied by the orbit.
-/
namespace Rule30.Transit.Instruction
open Ruler Arithmetic
open Center (Edge)
open Front (Rays)

variable {x : Row} {a b j : Int} {p i k n : Nat} {r : Nat → Int}
  {v : Block} {f g : Op} {w : Tape}

theorem moved (h : Rays x p r) (k : Nat) : Rays (beat x k) p r := by
  intro i
  rw [beat,← add]
  exact h.shift i _

theorem finite_seed (e : Edge x a) (stop : ∀ j>b, x j=false) (k : Nat) :
    Edge (beat x k) (a-10*k) ∧ ∀ j>b, beat x k j=false := by
  constructor
  · have edge := e.after (5*k)
    constructor
    · rw [beat,frame,show a-10*↑k+↑(5*k:Nat)=a-↑(5*k:Nat) by omega]
      exact edge.1
    intro j lt
    exact edge.2 _ (by omega)
  intro j lt
  let z : Row := fun _ => false
  have flat (t : Nat) (q : Int) : run z t q=false := by
    induction t generalizing q with
    | zero => rfl
    | succ t ih => rw [run,step,ih,ih,ih];rfl
  exact (same (y:=z) (a:=j) (x:=x) (fun u l => stop u (by omega)) (5*k) _ (by omega)).trans
    (flat _ _)

/-- This seed needs no further changes. d u is the beat at which
programmed gate u should execute. The source order counts outward
from the rightmost changed cell. -/
def prepare (x : Row) (p : Nat) (r : Nat → Int) (i k n : Nat)
    (d : Nat → Nat) (w : Tape) :=
  beat x (k+p*2^i*encode x p r i k (fun u => .gate (d u)) w n)

theorem programmed (h : Rays x p r) (i k n : Nat) (d : Nat → Nat) (w : Tape) :
    let y := prepare x p r i k n d w
    Rays y p r ∧ (∀ j>r i, y j=beat x k j) ∧
      ∀ z u, u<n → (current y (r (i+u)-2) (p*2^(i+n)*z+d u)).shear=w u := by
  let s := fun u => Signal.gate (d u)
  let m := encode x p r i k s w n
  have good := (script h i k n s w).2
  refine ⟨moved h _,?_,fun z u l => ?_⟩
  · simpa [prepare,s] using (good 0).1
  have c := (good z).2 u l
  rw [packet] at c
  change (Signal.gate (d u)).sense (beat x (k+p*2^i*m+p*2^(i+n)*z)) (r (i+u)) = w u at c
  rw [← beat.add,Signal.gate_eq] at c
  exact c

theorem Event.pair (h : Event x r i j v f g n w k) : Pair (beat x k) j 5 v f g := by
  have q := h.2.2.1
  rw [current,Nat.mul_succ,add] at q
  exact ⟨h.1,h.2.1,q⟩

/-- A base two-instruction computation and an arbitrary additional
script execute on one trajectory. All signals recur at the same period. -/
theorem together (h : Rays x p r) (left : r i<j) (lib : All x p r i j)
    (v : Block) (f g : Op) (n : Nat) (s : Nat → Signal) (w : Tape) :
    ∃ k, ∀ z,
      let y := beat x (k+p*2^(i+n)*z)
      Pair y j 5 v f g ∧ Agree n (packet y r i s) w := by
  obtain ⟨k,q⟩ := lib v f g 0 w
  have base : Pair (beat x k) j 5 v f g := by simpa using (q 0).pair
  let m := encode x p r i k s w n
  refine ⟨k+p*2^i*m,fun z => ?_⟩
  obtain ⟨safe,ok⟩ := (script h i k n s w).2 z
  refine ⟨?_,ok⟩
  have a : Pair (beat x (k+p*2^i*m+p*2^(i+n)*z)) j 5
      (read (beat x (k+p*2^i*m+p*2^(i+n)*z)) j) f g :=
    base.transfer (fun u lo _ => (safe u (by omega)).symm)
  have value : read (beat x (k+p*2^i*m+p*2^(i+n)*z)) j=v := by
    rw [← base.1,read,read,safe _ (by omega),safe _ (by omega)]
  rw [value] at a
  exact a

/-- On every nonempty finite seed, programs of arbitrary finite lengths
can be selected by a finite change of origin in time. No choice by the
observer is required during execution. -/
theorem programs (e : Edge x a) (stop : ∀ j>b, x j=false) :
    ∃ r, Rays x 1 r ∧ ∀ i n d w,
      let y := prepare x 1 r i 0 n d w
      Rays y 1 r ∧ (∃ c, Edge y c) ∧ (∀ j>b, y j=false) ∧
      (∀ j>r i, y j=x j) ∧
      ∀ z u, u<n → (current y (r (i+u)-2) (2^(i+n)*z+d u)).shear=w u := by
  obtain ⟨r,h,_⟩ := Front.finite e stop 1 (by decide)
  refine ⟨r,h,fun i n d w => ?_⟩
  obtain ⟨q,u,v⟩ := programmed h i 0 n d w
  have bounds := finite_seed e stop (0+1*2^i*encode x 1 r i 0 (fun u => .gate (d u)) w n)
  exact ⟨q,⟨_,bounds.1⟩,bounds.2,by simpa [beat,origin] using u,by simpa using v⟩

end Rule30.Transit.Instruction
