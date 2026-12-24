import Rule30.BobbinLogicTailPrimeEpochSwitchStripMeasure

/-! An exact first-return certificate for the 00 control state.
Time and displacement are counted in ticks and settled pairs. -/
namespace Rule30.WriteChain.Strip.Head

def Hit (w : Word) (d n : Nat) :=
  Ready (evolve w d) ∧ place w d=n ∧ ∀i,0<i → i<d → ¬Ready (evolve w i)

variable {w : Word} {d n : Nat}

theorem normalAt (h : Ready w) : normal w := by
  have k : (cut w).1=0 := by
    apply Nat.eq_zero_of_not_pos
    simp [cutPositive,h.2]
  have e := join w
  rw [k] at e
  exact e

theorem tail (w : Word) (d : Nat) : evolve w (d+1)=evolve (tick w) d := by
  rw [Nat.add_comm,add]
  rfl

theorem count (w : Word) (d : Nat) : place w (d+1)=skip w+place (tick w) d := by
  have p := width w (d+1)
  have q := width (tick w) d
  have r := accounting w
  rw [tail] at p
  omega

theorem hit (h : Ready (tick w)) (k : skip w=n) : Hit w 1 n :=
  ⟨h,by rw [place,place,Nat.zero_add,evolve,k],fun i l p => by omega⟩

theorem Hit.before (h : Hit (tick w) d n) (a : atBit (tick w) 0=true)
    {p : Nat} (k : skip w=p) : Hit w (d+1) (p+n) := by
  refine ⟨by rw [tail];exact h.1,by rw [count,k,h.2.1],?_⟩
  intro i l g
  cases i with
  | zero => omega
  | succ i =>
    rw [tail]
    by_cases e : i=0
    · rw [e,evolve]
      exact fun y => Bool.noConfusion (a.symm.trans y.1)
    exact h.2.2 i (by omega) (by omega)

theorem Hit.begin (h : Hit (tick w) d n) (a : Ready w) : Hit w (d+1) n := by
  have e := h.before a.read.1 a.still
  rwa [Nat.zero_add] at e

theorem held (a : atBit w 0=true) (k : skip w=0) : Hit w 1 0 := by
  have f : atBit (tick w) 0=false := by rw [holds k,atRaw,atBit,a];rfl
  have s : normal (tick w) := clean _
  refine hit ⟨f,?_⟩ k
  cases l : atBit (tick w) 1 with
  | false => rfl
  | true => exact False.elim (s.miss.elim (fun p => p f) (fun p => p l))

theorem high (a : atBit w 0=true) (b : atBit w 1=true) : Hit w 1 0 :=
  held a (sign _ a b)

theorem read (h : Ready w) (t : Test w=true) : Hit w 2 0 :=
  (hit (h.repeat t) (h.retry t)).begin h

theorem stay (h : Pair w false false) (e : atBit w 4=false) (f : atBit w 5=false) :
    Hit w 2 1 := by
  obtain ⟨a,b⟩ := h.enter e f
  exact (hit b a).begin h.1

theorem turn (h : Pair w false false) (e : atBit w 4=true) : Hit w 3 1 := by
  obtain ⟨a,b⟩ := h.leave e
  exact ((high b.1 b.2.1).before b.1 a).begin h.1

end Rule30.WriteChain.Strip.Head
