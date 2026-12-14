import Rule30.WatchHeadCompareUse

/-!
A and B−1 are the amounts before the launch. A is odd and positive.
The update raises B−1 to B, with B≥A, leaving A unchanged. Thus
equality can appear (B=A) or disappear (B=A+1). Both amounts and
the logical records are taken from one row.
-/
namespace Rule30.HeadCompare
open HeadBalances (Counts Holds Form Port Bits)
open PhaseReader (atSite)

structure Case where
  delay : Nat
  gap : Nat
  x : Bool
  y : Bool
  z : Bool

namespace Case
variable (c : Case)

def a := 2*c.delay+1
def b := c.a+c.gap
def equal := decide (c.gap=0)
def now : Counts := ⟨c.a,c.b,false,false,false,false⟩
def prior : Counts := ⟨c.a,c.b-1,true,true,c.now.bits.prior.u,c.now.bits.prior.w⟩
def start := c.now.left+2102
def time := ticks c.delay
def meet := c.start+17+2*(c.time:Int)

theorem positions :
    c.now.left= -2048-2048*c.delay ∧
    c.now.right=2048+2048*c.delay+1024*c.gap ∧
    c.start+↑c.time=1035 ∧ c.meet+1024*c.gap=c.now.right-15 ∧
    c.start+17<c.now.right-17 := by
  simp only [meet,start,time,ticks,now,Counts.left,Counts.right,HeadBalances.measure,b,a]
  simp
  omega

theorem prior_bits : c.prior.bits=c.now.bits.prior := by
  have h := HeadSplit.parity (c.b-1)
  rw [show c.b-1+1=c.b by unfold b a;omega] at h
  simp [prior,now,Counts.bits,Bits.prior,h]

theorem prior_positions :
    c.prior.left=c.now.left+512 ∧ c.prior.right=c.now.right-512 := by
  simp [prior,now,Counts.left,Counts.right,HeadBalances.measure,b,a]
  omega

theorem changed : c.prior.next=c.now := by
  have bit := c.prior_bits
  have d : c.prior.bits.step=c.now.bits := by rw [bit,Bits.inverse]
  have g : c.b-1+1=c.b := by unfold b a;omega
  rw [Counts.next,d]
  simp [prior,now,Counts.bits,g]

theorem previous_equal : decide (c.prior.a=c.prior.b) = decide (c.gap=1) := by
  simp [prior,b,a]
  omega

theorem current_equal : decide (c.now.a=c.now.b) = c.equal := by
  simp [now,b,equal]

theorem unbounded (m : Nat) :
    (c.now.iterate (2*m)).a=c.a+m ∧ (c.now.iterate (2*m)).b=c.b+m ∧
    decide ((c.now.iterate (2*m)).a=(c.now.iterate (2*m)).b)=c.equal := by
  obtain ⟨p,q,_⟩ := c.now.together m
  rw [p,q]
  simp only [Nat.add_right_cancel_iff,c.current_equal]
  exact ⟨rfl,rfl,trivial⟩

def channel (i : Int) := (store c.x c.y c.z).testBit (i-c.start).toNat

structure Ready (v : Row) : Prop where
  balances : Holds v c.now
  gap : ∀ i, c.start≤i → i<c.now.right-17 → v i=c.channel i

variable {c} {v : Row}

private theorem Ready.zeros (h : c.Ready v) (i : Int) (l : c.start+17<i)
    (g : i<c.now.right-15) : v i=false := by
  by_cases u : i<c.now.right-17
  · rw [h.gap _ (by omega) u,channel]
    have p : ∀ x y z : Bool, store x y z<2^18 := by decide +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (p _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_,_,_,a,b⟩ := (Form.port h.balances).read
  rcases (show i=c.now.right+(-16) ∨ i=c.now.right+(-17) by omega) with e|e
  · rw [e];exact a
  rw [e];exact b

private theorem Ready.marker (h : c.Ready v) (z : c.gap=0) :
    Packet.Has v (c.now.right-15) 13 (mark true true) := by
  have a : c.now.bits=⟨false,true,true,false,false⟩ := by
    have p : HeadSplit.odd c.a=true := by simp [HeadSplit.odd,Case.a]
    simp [now,Counts.bits,b,z,p]
  have off := Form.port h.balances
  rw [a] at off
  have table : ∀ i : Fin 13, (mark true true).testBit i.val =
      (Bits.word ⟨false,true,true,false,false⟩).testBit (i.val+2) := by decide +kernel
  intro i hi
  rw [table ⟨i,hi⟩]
  dsimp only
  rw [off (i+2),atSite]
  congr 1
  omega

theorem Ready.path (h : c.Ready v) :
    Path v c.start c.delay c.x c.y c.z c.equal c.equal := by
  have p := c.positions
  change _ ∧ _ ∧ _ ∧ c.start+17+2*↑(ticks c.delay)+1024*↑c.gap=c.now.right-15 ∧ _ at p
  constructor
  · intro i hi
    rw [h.gap _ (by omega) (by omega),channel,show (c.start+↑i-c.start).toNat=i by omega]
  · intro i l g
    exact h.zeros i l (by omega)
  by_cases z : c.gap=0
  · rw [show c.equal=true by simp [equal,z],
      show c.start+17+2*↑(ticks c.delay)=c.now.right-15 by omega]
    exact h.marker z
  rw [show c.equal=false by simp [equal,z]]
  intro i hi
  have w := length c.delay
  rw [h.zeros _ (by omega) (by omega)]
  simp [mark]

end Case
end Rule30.HeadCompare
