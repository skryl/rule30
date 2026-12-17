import Rule30.PentaTollEastStrikeGridFifoCadenceGlide

/-! No extra register. The ordinary rightmost high gives an
unambiguous date and the row's displacement. Before it arrives the
one-cell path is completely blank. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

structure Front (x : Row) (k : Nat) : Prop where
  positive : 0<k
  high : x (-↑k)=true
  blank : ∀i : Int,-↑k<i → x i=false

def marker (w : Word) (a : Nat) :=
  decide (a<w.length) && play w a && (List.range a).all fun i => !play w i

def offset (a : Nat) := (a-1).log2
def origin (a : Nat) := 2^(offset a+1)-a

def query (cut k t : Nat) (i : Int) :=
  if i+↑k≤t then date ((t:Int)-i).toNat t else cut+1

variable {x : Row} {k cut : Nat} (g : Front x k)
include g

theorem blank : ∀i : Int,0<i → x i=false := fun i b => g.blank i (by omega)

theorem empty (i : Int) (t : Nat) (b : (t:Int)-↑k<i) : run x t i=false := by
  have h := Cascade.ahead x (-↑k) g.blank t (-↑k+(t:Int)-i) (by omega)
  rwa [Cascade.frame,show -↑k+(t:Int)-(-↑k+↑t-i)=i by omega] at h

theorem before (t : Nat) (b : t<2^(k+1)) : trace x t=false := by
  have u : t.log2<k+1 := by
    by_cases z : t=0
    · rw [z];simp [Nat.log2]
    exact (Nat.log2_lt z).mpr b
  have := g.positive
  exact empty g (site t) t (by unfold site depth;omega)

theorem first : trace x (2^(k+1))=true := by
  have h := physical x (blank g) k 0
  rwa [date,Nat.zero_mod,Nat.add_zero,run,Int.natCast_zero,Int.zero_sub,g.high] at h

theorem measured (l : cut<2^k) (t : Nat) (i : Int) :
    cut<query cut k t i ∧ trace x (query cut k t i)=run x t i := by
  rw [query]
  split
  · have h : cut.log2≤k := by
      by_cases z : cut=0
      · rw [z];simp [Nat.log2]
      exact Nat.le_of_lt ((Nat.log2_lt z).mpr l)
    exact late x (blank g) cut t i (by omega)
  exact ⟨by omega, (before g (cut+1) (by rw [Nat.pow_succ];omega)).trans
    (empty g i t (by omega)).symm⟩

theorem identifies (l : cut<2^k) (n a : Nat)
    (h : marker (segment (trace x) cut n) a=true) :
    offset a=k ∧ origin a=cut := by
  simp only [marker,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.and_eq_true,
    segmentLength,decide_eq_true_eq] at h
  obtain ⟨⟨r,e⟩,d⟩ := h
  rw [segment,played _ _ _ r] at e
  have y : cut+a=2^(k+1) := by
    rcases Nat.lt_trichotomy (cut+a) (2^(k+1)) with u|u|u
    · rw [before g _ u] at e
      contradiction
    · exact u
    have v := d (2^(k+1)-cut) (by rw [Nat.pow_succ] at *;omega)
    rw [segmentAt _ _ _ _ (by rw [Nat.pow_succ];omega) (by omega),first g] at v
    contradiction
  rw [Nat.pow_succ] at y
  have z : offset a=k := by
    obtain ⟨i,j⟩ := Nat.exists_eq_add_of_le (show 2^k≤a-1 by omega)
    rw [offset,j,logarithm (by omega)]
  exact ⟨z,by rw [origin,z,Nat.pow_succ];omega⟩

theorem found (l : cut<2^k) (n : Nat) (b : 2^(k+1)<n) :
    let a := 2^(k+1)-cut
    a<n ∧ marker (segment (trace x) cut n) a=true := by
  have u : cut≤2^(k+1) := by rw [Nat.pow_succ];omega
  dsimp only
  simp only [marker,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.and_eq_true,
    segmentLength,decide_eq_true_eq]
  refine ⟨by omega,⟨by omega,?_⟩,?_⟩
  · rw [segmentAt _ _ _ _ u (by omega),first g]
  intro i h
  rw [segment,played _ _ _ (by omega)]
  exact before g _ (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Glide
