import Rule30.BobbinLogicTailPrimeEpochSwitchStripControl

/-! Exact first move for every 00 instruction. The 11 case
branches on the following OR, for either four or eight ticks. -/
namespace Rule30.WriteChain.Strip

def Delay (w : Word) (d : Nat) :=
  (∀i,i+1<d → skip (evolve w i)=0) ∧ 0<skip (evolve w (d-1))

variable {w : Word} {n d : Nat}

theorem Delay.wait (h : Delay (tick w) n) (e : skip w=0) (p : 0<n) : Delay w (n+1) := by
  have a (m : Nat) : evolve w (m+1)=evolve (tick w) m := by rw [Nat.add_comm,add];rfl
  constructor
  · intro i l
    cases i with
    | zero => exact e
    | succ i => rw [a];exact h.1 _ (by omega)
  rw [show n+1-1=(n-1)+1 by omega,a]
  exact h.2

theorem Delay.before (h : Delay w n) (l : d<n) : place w d=0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [place,ih (by omega),h.1 _ l]

theorem Delay.moved (h : Delay w n) (p : 0<n) : 0<place w n := by
  have e := h.2
  rw [show n=n-1+1 by omega,place]
  omega

theorem Delay.two (h : Delay (tick (tick w)) n) (e : Ready w) (t : Test w=true)
    (p : 0<n) : Delay w (n+2) :=
  (h.wait (e.retry t) p).wait e.still (by omega)

theorem Pair.delay2 (h : Pair w false false) : Delay w 2 := by
  refine ⟨fun i l => ?_,h.xx⟩
  rw [show i=0 by omega]
  exact h.1.still

theorem Pair.delay4 (h : Pair w true false) : Delay w 4 :=
  h.yx.delay2.two h.1 (by rw [Test,h.2.1];rfl) (by decide)

theorem Pair.delay6 (h : Pair w false true) : Delay w 6 :=
  h.xy.delay4.two h.1 (by rw [Test,h.2.1,h.2.2];rfl) (by decide)

theorem Pair.branch (h : Pair w true true) :
    Delay w (if Next w then 8 else 4) := by
  have t : Test w=true := by rw [Test,h.2.1];rfl
  have a := h.yy
  cases b : Next w with
  | false => rw [b] at a;exact a.delay2.two h.1 t (by decide)
  | true => rw [b] at a;exact a.delay6.two h.1 t (by decide)

theorem Ready.deadline (h : Ready w) : ∃n,1≤n ∧ n≤4 ∧ Delay w (2*n) := by
  have r : Pair w (atBit w 2) (atBit w 3) := ⟨h,rfl,rfl⟩
  cases a : atBit w 2 <;> cases b : atBit w 3 <;> rw [a,b] at r
  · exact ⟨1,by decide,by decide,r.delay2⟩
  · exact ⟨3,by decide,by decide,r.delay6⟩
  · exact ⟨2,by decide,by decide,r.delay4⟩
  have l := r.branch
  cases e : Next w <;> rw [e] at l
  · exact ⟨2,by decide,by decide,l⟩
  · exact ⟨4,by decide,by decide,l⟩

end Rule30.WriteChain.Strip
