import Rule30.Quad.WaveRecall
import Rule30.Quad.WaveTape

/-! Observation every 1,024 ticks gives a binary register of
arbitrary precision. The same deep tap which locates the carry
runs two addressed writes on four adjacent rays. -/
namespace Rule30.Quad.Wave
open Ruler

namespace Tape
variable (e : Tape)

theorem agrees (i n t : Nat) :
    Fixed (frame e.row t) (e.tap i) (1024*n) ↔ 2^i ∣ n := by
  constructor
  · induction i with
    | zero => intro _;simp
    | succ i ih =>
      intro h
      obtain ⟨m,rfl⟩ := ih (fun k hk => h k (by have := e.grows i;omega))
      have a := h (e.tap i) (e.grows i)
      rw [←Nat.mul_assoc] at a
      have b := ((e.edge i).shift t).parity m
      rw [period,a] at b
      have v : m%2=0 := by
        by_cases u : m%2=1
        · simp [u] at b
        omega
      refine ⟨m/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(m/2)=m by omega]
  rintro ⟨m,rfl⟩
  rw [←Nat.mul_assoc]
  exact ((e.edge i).shift t).fixed.repeat m

/-- This is a comparison of two actual rows. It applies at any
intermediate phase, including the samples used for writing. -/
theorem register (i a b t : Nat) (h : a≤b) :
    (∀ k>e.tap i,frame e.row (t+1024*b) k=frame e.row (t+1024*a) k) ↔ 2^i ∣ b-a := by
  rw [show t+1024*b=t+1024*a+1024*(b-a) by omega,add]
  exact e.agrees i _ _

theorem activated (i n t : Nat) :
    Edge (frame e.row t) (e.tap i) (1024*n) ↔ 2^i ∣ n ∧ ¬2^(i+1) ∣ n := by
  constructor
  · intro h
    refine ⟨(e.agrees i n t).mp h.fixed,?_⟩
    intro a
    exact h.1 ((e.agrees (i+1) n t).mpr a _ (e.grows i))
  rintro ⟨d,b⟩
  obtain ⟨m,rfl⟩ := d
  have v : m%2=1 := by
    by_cases a : m%2=0
    · apply False.elim
      apply b
      refine ⟨m/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(m/2)=m by omega]
    omega
  refine ⟨?_,(e.agrees i _ t).mpr ⟨m,rfl⟩⟩
  rw [←Nat.mul_assoc,←period,((e.edge i).shift t).parity,v]
  simp

def sample (i m : Nat) := delay (e.tap i)+period i*m

/-- At the aligned start the command is zero on even visits.
On odd visits this very cell is the first difference from the
reference phase. The other three cells have no input restriction. -/
theorem visit {i : Nat} (a : e.width+756≤i) (m : Nat) :
    let j := e.tap i
    let x := frame e.row (e.sample i m)
    Track x j .far (period i) ∧ Readout x j .far ∧ x j=decide (m%2=1) ∧
    frame e.row (e.sample i (m+1)) j=frame x 250 j := by
  have g := e.active a
  obtain ⟨r,c,b⟩ := g.repeat m
  have z := congrArg Bits.c (e.left.cleared (e.remote a))
  change frame e.row (delay (e.tap i)) (e.tap i)=false at z
  rw [z,Bool.false_xor] at c
  dsimp only [sample]
  rw [add,add e.row]
  exact ⟨g.always m,r,c,b⟩

theorem carry {i : Nat} (a : e.width+756≤i) (m : Nat) :
    let j := e.tap i
    let x := frame e.row (e.sample i (2*m+1))
    Rightmost x (frame e.row (delay j)) j ∧
    delta x 130 (j-1)=false ∧ delta x 130 (j-2)=true ∧
    delta (frame x 130) 82 (j-2)=frame x 130 (j-1) ∧
    delta (frame x 130) 82 (j-3)=(!frame x 130 (j-1)) := by
  obtain ⟨_,r,c,_⟩ := e.visit a (2*m+1)
  rw [show (2*m+1)%2=1 by omega] at c
  have h := r.first
  rw [c] at h
  dsimp only
  refine ⟨?_,h.1,h.2,r.second⟩
  constructor
  · have z := congrArg Bits.c (e.left.cleared (e.remote a))
    change frame e.row (delay (e.tap i)) (e.tap i)=false at z
    rw [c,z];decide
  rw [sample,add]
  exact ((e.edge i).shift _).fixed.repeat _

theorem unbounded (d : Nat) :
    ∃ i, e.tap i< -(d:Int) ∧ d<period i ∧
      ∀ m, Track (frame e.row (e.sample i m)) (e.tap i) .far (period i) ∧
        Readout (frame e.row (e.sample i m)) (e.tap i) .far := by
  have g (n : Nat) : n<period n := by
    induction n with
    | zero => decide
    | succ n ih => rw [period_next];have := period_min n;omega
  let i := e.width+756+d
  refine ⟨i,by have := e.below i;unfold i at *;omega,by have := g i;unfold i at *;omega,?_⟩
  intro m
  have v := e.visit (i:=i) (by unfold i;omega) m
  exact ⟨v.1,v.2.1⟩

end Tape
end Rule30.Quad.Wave
