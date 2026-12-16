import Rule30.PentaHeddleAlarm

/-! Fixed contact addresses for every actual head and every active
append, through both full sweeps. The mask readings are shared by
the two candidate branches of a given job. -/
namespace Rule30.Penta.Heddle
open HiddenTile.Ivy.Fifo (Word table)
set_option Elab.async false

def phase (n k : Nat) : Bool := decide (¬(k<2*n ∧ k%2=0))
def atHead (n k : Nat) := 6*k+(phase n k).toNat
def atMask (k j : Nat) := 6*k+2+2*j
def pop (b : Bool) (n k : Nat) := ray b n (atHead n k)
def mask (b : Bool) (n k j : Nat) := ray b n (atMask k j)
def record (b : Bool) (n k : Nat) :=
  if pop b n k then (table loom k).zipWith (· ^^ ·) [mask b n k 0,mask b n k 1] else []

variable (b : Bool) (n k j : Nat)

theorem order (l : k<4*n) (a : j<2) :
    atHead n k<atMask k j ∧ atMask k j<6*(k+1) ∧ 6*(k+1)≤span n := by
  unfold atHead atMask span
  cases phase n k <;> simp <;> omega

theorem legal (l : k<4*n) : atHead n k≤span n := by
  obtain ⟨x,y,z⟩ := order n k 0 l (by decide)
  omega

theorem literal (l : k<4*n) : pop b n k=head b n k := by
  rw [pop,physical b n _ (legal n k l),atHead,phase,head]
  split
  · rename_i h
    rw [decide_eq_false (show ¬¬(k<2*n ∧ k%2=0) from fun z => z h),Bool.toNat_false,
      decide_eq_false (show (6*k+0)%2≠1 by omega)];simp
  rename_i h
  rw [decide_eq_true h,Bool.toNat_true,decide_eq_true (show (6*k+1)%2=1 by omega)]
  simp

theorem heads (l : k<4*n) : (tape b n k).head?=some (pop b n k) := by
  rw [literal b n k l,reads b n k l]

theorem key (l : k<4*n) (a : j<2) : mask b n k j=b := by
  obtain ⟨x,y,z⟩ := order n k j l a
  rw [mask,physical _ _ _ (by omega),decide_eq_false (show atMask k j%2≠1 by unfold atMask;omega)]
  simp

theorem issued (l : k<4*n) :
    record b n k=(Veil.issue loom k (pop b n k)).map (fun d => d ^^ b) := by
  rw [record,Veil.issue,key b n k 0 l (by decide),key b n k 1 l (by decide)]
  cases pop b n k <;> rfl

def nextSlot (n i j : Nat) := 2*n+2*i+j

theorem active (i : Nat) (l : i<n) : sender b i<4*n := by
  cases b <;> simp [sender] <;> omega

theorem pair (i : Nat) (l : i<n) :
    record b n (sender b i)=[true,true] ∧
    record b n (sender (!b) i)=[] := by
  have z := heads b n (sender b i) (active b n i l)
  obtain ⟨h,_,t⟩ := tail b n i l
  have a := Option.some.inj (z.symm.trans h)
  rw [issued b n _ (active b n i l),a,Veil.issue,t,record,
    literal b n _ (active (!b) n i l)]
  cases b <;> simp [sender,head] <;> omega

theorem returnBit (i : Nat) (l : i<n) (a : j<2) :
    let k := sender b i
    let m := nextSlot n i j
    m=k+(tape b n k).length+j ∧
    (record b n k)[j]?=some (phase n m) ∧
    (table loom k)[j]?=some (pop b n m) ∧
    atHead n k<atMask k j ∧ atMask k j<atHead n m ∧
    pop b n m=(mask b n k j ^^ phase n m) := by
  have h := active b n i l
  have a1 : sender b i<nextSlot n i j := by
    cases b <;> simp [sender,nextSlot] <;> omega
  have a2 : nextSlot n i j<4*n := by unfold nextSlot;omega
  have p : phase n (nextSlot n i j)=true := by
    rw [phase];exact decide_eq_true (by unfold nextSlot;omega)
  have r : pop b n (nextSlot n i j)=(!b) := by
    rw [literal b n _ a2,head,if_neg (by unfold nextSlot;omega)]
  obtain ⟨_,t,e⟩ := tail b n i l
  obtain ⟨u,v,_⟩ := order n _ j h a
  refine ⟨?_,?_,?_,u,?_,?_⟩
  · rw [t];rfl
  · rw [(pair b n i l).1,p]
    rcases j with _|_|_ <;> first | rfl | omega
  · rw [e,r]
    rcases j with _|_|_ <;> first | rfl | omega
  · unfold atHead;omega
  rw [r,p,key b n _ _ h a];simp

end Rule30.Penta.Heddle
