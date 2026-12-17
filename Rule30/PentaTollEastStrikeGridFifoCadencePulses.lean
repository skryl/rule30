import Rule30.PentaTollEastStrikeGridFifoCadenceJumps

/-! The ten-bit word occurs arbitrarily late on the untouched
universal installation. Every occurrence is at a power of two plus
one. Two occurrences, even nonconsecutive ones, give the exact start
tick of a finite recording. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

theorem excursion (q : Nat) (l : 8≤q) (g : q%2=1) (a : base q= -28)
    (i : Nat) (b : i<10) : move (2^q+1+i)=ray i := by
  have u : (2^q+1+i).log2=q := by
    rw [Nat.add_assoc]
    exact logarithm (by have := margin l;omega)
  rw [move,u,bump,a,ray]
  split <;> split <;> omega

theorem occurs {P w : Word} (a : Board P w) (h : initial gate a.x) (cut : Nat) :
    ∃t,cut<t ∧ seen (trace a.x) t := by
  let n := (settings a).power+(settings a).d+cut+30
  let q := index (-28) n+1
  obtain ⟨b,_,d⟩ := reach (-28) n
  have p : (settings a).power+(settings a).d+cut+30+8≤index (-28) n := b
  have g : q%2=1 := by unfold q index;omega
  have l : 8≤q := by unfold q;omega
  refine ⟨2^q+1,by have : q<2^q := Nat.lt_two_pow_self;unfold q at *;omega,?_⟩
  intro i r
  unfold trace sample
  rw [excursion q l g d i r,show 2^q+1+i=i+1+2^q*1 by omega]
  apply Eq.trans _ (real h i r)
  exact repeats _ _ _ _ _ (by unfold ray q;split <;> omega)

def spotted (w : Word) (a : Nat) :=
  decide (a+10≤w.length) &&
    ((List.range 10).all fun i => play w (a+i)==word i)

def start (a b : Nat) := 2^((b-a).log2+1)+1-b

theorem matchAt (f : Bits) (cut n a : Nat) :
    spotted (segment f cut n) a=true ↔ a+10≤n ∧ seen f (cut+a) := by
  simp only [spotted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq,segmentLength]
  constructor
  · rintro ⟨l,g⟩
    refine ⟨l,?_⟩
    intro i b
    have e := g i b
    rw [segment,played _ _ _ (by omega)] at e
    rwa [Nat.add_assoc]
  rintro ⟨l,g⟩
  exact ⟨l,fun i b => by rw [segment,played _ _ _ (by omega),←Nat.add_assoc];exact g i b⟩

theorem decode {cut a b i j : Nat} (g : a<b) (l : cut+a=2^i+1) (r : cut+b=2^j+1) :
    start a b=cut := by
  have u : i<j := by
    rcases Nat.lt_or_ge i j with e|e
    · exact e
    have := Nat.pow_le_pow_right (by decide : 0<2) e
    omega
  cases j with
  | zero => omega
  | succ j =>
    have t := Nat.pow_le_pow_right (by decide : 0<2) (show i≤j by omega)
    have z : 0<2^i := Nat.two_pow_pos _
    have k : (b-a).log2=j := by
      rw [Nat.pow_succ] at r
      obtain ⟨m,v⟩ := Nat.exists_eq_add_of_le (show 2^j≤b-a by omega)
      rw [v]
      exact logarithm (by omega)
    rw [start,k]
    omega

theorem origin {x : Row} {cut n a b : Nat} (g : a<b)
    (l : spotted (segment (trace x) cut n) a=true)
    (r : spotted (segment (trace x) cut n) b=true) : start a b=cut := by
  obtain ⟨i,v⟩ := forced x _ ((matchAt _ _ _ _).mp l).2
  obtain ⟨j,u⟩ := forced x _ ((matchAt _ _ _ _).mp r).2
  exact decode g v u

theorem pair {P w : Word} (a : Board P w) (h : initial gate a.x) (cut : Nat) :
    ∃i j k,i<j ∧ ∀n,k≤n → j<n ∧ spotted (segment (trace a.x) cut n) i=true ∧
      spotted (segment (trace a.x) cut n) j=true := by
  obtain ⟨r,b,g⟩ := occurs a h cut
  obtain ⟨s,e,f⟩ := occurs a h r
  refine ⟨r-cut,s-cut,s+10,by omega,?_⟩
  intro n l
  rw [matchAt,matchAt,Nat.add_sub_of_le (show cut≤r by omega),
    Nat.add_sub_of_le (show cut≤s by omega)]
  exact ⟨by omega,⟨by omega,g⟩,by omega,f⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
