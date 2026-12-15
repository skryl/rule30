import Rule30.Quad.GliderPulseAddress

/-! An explicit fifteen-state transition table. States 0 through 12
track the longest suffix which is a prefix of the pulse. At 12 the
next ordinary bit is latched forever. -/
namespace Rule30.Quad.Glider.Pulse.Sensor
open Branch (Block)
open Lamp.Block (total)
open Fetch (input bits)

inductive Mode where
  | scan (k : Fin 13)
  | done (q : Bool)

def advance (k : Fin 13) (b : Bool) : Fin 13 :=
  if b then ([1,1,1,1,5,6,7,8,9,1,11,1,1] : List (Fin 13)).get k
  else ([0,2,3,4,0,2,2,2,2,10,3,12,3] : List (Fin 13)).get k

def next (m : Mode) (b : Bool) :=
  match m with
  | .scan k => if k=12 then Mode.done b else .scan (advance k b)
  | .done q => Mode.done q

def poll (x : Row) : Nat → Mode
  | 0 => .scan 0
  | n+1 => next (poll x n) (run x n (-1757))

def accepts (x : Row) := ∃ n,poll x n=.done true

private def mask (k : Fin 13) : Nat :=
  [1,3,5,9,17,35,67,131,259,515,1029,2051,4101].get k

private def fits (x : Row) (n r : Nat) :=
  r≤n ∧ ∀ i<r,run x (n-r+i) (-1757)=(1521:Nat).testBit i

private def agrees (x : Row) (n : Nat) (k : Fin 13) :=
  ∀ i : Fin 13,fits x n i.val ↔ (mask k).testBit i.val=true

private def holds (x : Row) (n : Nat) : Mode → Prop
  | .scan k => agrees x n k ∧ ∀ s,s+12<n → ¬signal x s
  | .done q => ∃ t,first x t q ∧ t+12<n

variable {x : Row} {n r : Nat} {k : Fin 13} {m : Mode}

private theorem step (x : Row) (n r : Nat) : fits x (n+1) (r+1) ↔
    fits x n r ∧ run x n (-1757)=(1521:Nat).testBit r := by
  unfold fits
  rw [Nat.add_sub_add_right]
  constructor
  · rintro ⟨l,h⟩
    have b := h r (by omega)
    rw [Nat.sub_add_cancel (by omega)] at b
    exact ⟨⟨by omega,fun i e => h i (by omega)⟩,b⟩
  rintro ⟨⟨l,h⟩,b⟩
  refine ⟨by omega,?_⟩
  intro i e
  by_cases g : i=r
  · rw [g,Nat.sub_add_cancel l,b]
  exact h i (by omega)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

private theorem table : ∀ k : Fin 13,k≠12 → ∀ b : Bool,
    (mask (advance k b)).testBit 0=true ∧ ∀ r : Fin 12,
    ((mask (advance k b)).testBit (r.val+1)=true ↔
      (mask k).testBit r.val=true ∧ b=(1521:Nat).testBit r.val) := by
  decide +kernel

private theorem complete (h : agrees x n k) : fits x n 12 ↔ k=12 := by
  have e : ∀ j : Fin 13, (mask j).testBit 12=true ↔ j=12 := by decide +kernel
  exact (h 12).trans (e k)

private theorem progress (a : agrees x n k) (h : k≠12) :
    agrees x (n+1) (advance k (run x n (-1757))) := by
  intro i
  have v := table k h (run x n (-1757))
  cases i with
  | mk j lt =>
    dsimp only
    cases j with
    | zero => exact iff_of_true ⟨Nat.zero_le _,fun _ e => by omega⟩ v.1
    | succ j =>
      have p : fits x n j ↔ (mask k).testBit j=true := a ⟨j,by omega⟩
      rw [step,p]
      exact (v.2 ⟨j,by omega⟩).symm

private theorem start (x : Row) : holds x 0 (.scan 0) := by
  refine ⟨?_,fun _ h => by omega⟩
  intro i
  change fits x 0 i.val ↔ (1:Nat).testBit i.val=true
  by_cases z : i.val=0
  · rw [z];exact iff_of_true ⟨by omega,fun _ h => by omega⟩ rfl
  have g : (1:Nat).testBit i.val=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [g]
  exact iff_of_false (fun h => z (Nat.eq_zero_of_le_zero h.1)) (by decide)

private theorem stable (h : holds x n m) : holds x (n+1) (next m (run x n (-1757))) := by
  cases m with
  | done b =>
    obtain ⟨t,g,l⟩ := h
    exact ⟨t,g,by omega⟩
  | scan k =>
    obtain ⟨a,z⟩ := h
    rw [next]
    split
    next e =>
      obtain ⟨l,f⟩ := (complete a).mpr e
      refine ⟨n-12,⟨⟨fun i => f i.val i.isLt,?_⟩,fun s _ lt => z s (by omega)⟩,by omega⟩
      rw [Nat.sub_add_cancel l]
    next e =>
      refine ⟨progress a e,?_⟩
      intro s g b
      by_cases l : s+12<n
      · exact z s l b
      apply e
      apply (complete a).mp
      exact ⟨by omega,fun i hi => by rw [show n-12=s by omega];exact b ⟨i,hi⟩⟩

private theorem valid (x : Row) (n : Nat) : holds x n (poll x n) := by
  induction n with
  | zero => exact start x
  | succ n ih => exact stable ih

theorem latched {t : Nat} {b : Bool} (f : first x t b) (g : t+12<n) : poll x n=.done b := by
  have h := valid x n
  cases e : poll x n with
  | scan k =>
    rw [e] at h
    exact False.elim (h.2 t g f.1.1)
  | done q =>
    rw [e] at h
    obtain ⟨u,a,_⟩ := h
    rcases Nat.lt_trichotomy t u with p|p|p
    · exact False.elim (a.2 t (Nat.zero_le _) p f.1.1)
    · subst u
      exact congrArg Mode.done (a.1.2.symm.trans f.1.2)
    exact False.elim (f.2 u (Nat.zero_le _) p a.1.1)

theorem exactRead (x : Row) : accepts x ↔ reports x := by
  constructor
  · rintro ⟨n,h⟩
    have a := valid x n
    rw [h] at a
    obtain ⟨t,f,_⟩ := a
    exact ⟨t,f⟩
  rintro ⟨t,f⟩
  exact ⟨t+13,latched f (by omega)⟩

theorem access (w : Block) (v : Nat → Bool) :
    accepts (input w (bits v)) ↔ total w≤0 ∧ v (-total w).toNat=true := by
  rw [exactRead,lookup]

end Rule30.Quad.Glider.Pulse.Sensor
