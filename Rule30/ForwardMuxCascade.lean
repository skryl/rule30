import Rule30.ForwardMuxControl

/-!
Every fourth multiplexer output is a changing source for the next
level. The sign is fixed on the whole orbit. Subsequent quarter
turns have unbounded addresses and consume changing answers from
their predecessors. All these samples use the same starting row.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Edge)
open ForwardQuarter (Scale Point visit marker period command)

variable {x : Tape} {s : Nat → Nat} {i j u p f : Nat}

private theorem unique_site (a : Point x p i) (b : Point x p j) : i=j := by
  have c {i j : Nat} (a : Point x p i) (b : Point x p j) : ¬i<j := by
    intro l
    have e := a.flip 0
    rw [b.low 0 l] at e
    exact (Bool.not_eq_self _).mp e.symm
  have := c a b
  have := c b a
  omega

theorem signal (h : Scale s x) (i k : Nat) :
    let y := visit x (period i) k
    command s y i=(y (s i) ^^ (x (s i) ^^ command s x i)) := by
  induction k with
  | zero => simp [visit,steps]
  | succ k ih =>
    let y := visit x (period i) k
    have t : Scale s y := h.shift _
    have e : steps y (period i) (s i)=(!y (s i)) := (t i).flip 0
    dsimp only
    rw [ForwardQuarter.visit_next,t.command_step,e,ih,Bool.not_xor]

def call (x : Tape) (k : Nat) := steps x (32768*k)

theorem Mux.calls (h : Mux x) (k : Nat) : Mux (call x k) := by
  induction k with
  | zero => rwa [call,Nat.mul_zero,steps]
  | succ k ih => rw [call,Nat.mul_succ,steps_add];exact ih.repeat

private theorem alternates (h : Point x p i) (k : Nat) :
    visit x p (k+1) i=(!visit x p k i) := by
  rw [ForwardQuarter.visit_next]
  exact (h.shift (p*k)).flip 0

theorem Mux.transfer (h : Mux x) (a : Scale s x) (k : Nat) :
    let y := call x (4*k+3)
    let z := visit x (period 7) (k+1)
    z 53=(y 53 ^^ control y) ∧
    z 53=(!(visit x (period 7) k 53)) ∧
    command s z 7=(z 53 ^^ (x 53 ^^ command s x 7)) := by
  have t := h.calls (4*k+3)
  have p : 53=s 7 := unique_site h.point (a 7)
  have e : visit x (period 7) (k+1)=steps (call x (4*k+3)) 32768 := by
    rw [call,visit,←steps_add,show period 7=131072 by decide,
      show 131072*(k+1)=32768*(4*k+3)+32768 by omega]
  refine ⟨by rw [e];exact t.execute,alternates h.point k,?_⟩
  have r := signal a 7 (k+1)
  rwa [←p] at r

theorem Anchor.cascade (h : Anchor .p0 x) (e : Edge x f) :
    let s := marker x f
    let y := steps x 2860
    s 7=53 ∧ ForwardQuarter.Runs s y (row y) ∧
    ∀ k,
      let w := call y (4*k+3)
      let z := visit y (period 7) (k+1)
      z 53=(w 53 ^^ control w) ∧ z 53=(!(visit y (period 7) k 53)) ∧
      command s z 7=(z 53 ^^ (y 53 ^^ command s y 7)) := by
  have a := ForwardQuarter.scale e
  have v := a.shift 2860
  exact ⟨unique_site (a 7) h.point,ForwardQuarter.runs v,fun k => h.mux.transfer v k⟩

end Rule30.ForwardMux
