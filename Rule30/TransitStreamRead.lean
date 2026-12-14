import Rule30.TransitStreamLatch

/-!
A marker flips at the first distant arrival. One tick later the
same physical output that stored the local OR receives the remote
bit, with polarity determined by the address. No cells on the
far side of the remote bit need preparation.
-/
namespace Rule30.Transit.Stream
open Carrier (ray advance)

variable {x : Row} {a : Int} {s t : Nat}

def parity (t : Nat) : Bool := decide (t%2=1)

theorem parity.succ (t : Nat) : parity (t+1)= !parity t := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

theorem hold (h : ∀ i, a-2*↑s<i → i≤a → x i=false) :
    ray x s a=x (a-2*↑s) := by
  induction s generalizing a with
  | zero => simp [ray,run]
  | succ s ih =>
    rw [advance,ih (a:=a-2) (fun i l r => h _ (by omega) (by omega)),
      ih (a:=a-1) (fun i l r => h _ (by omega) (by omega)),
      ih (a:=a) (fun i l r => h _ (by omega) (by omega)),
      h (a-1-2*↑s) (by omega) (by omega),h (a-2*↑s) (by omega) (by omega),
      show a-2-2*↑s=a-2*↑(s+1) by omega]
    simp [localRule]

/-- Along a right-moving ray the high delimiter immediately to the
right of the datum toggles it once per tick through this interval. -/
theorem swing (h : ∀ i, a-2*↑s+1<i → i<a → x i=false)
    (one : x (a-2*↑s+1)=true) :
    ray x s a=(x (a-2*↑s) ^^ parity s) := by
  induction s generalizing a with
  | zero => simp [ray,run,parity]
  | succ s ih =>
    have e : a-2-2*↑s=a-2*↑(s+1) := by omega
    rw [advance,ih (a:=a-2) (fun i l r => h _ (by omega) (by omega)) (by rwa [e]),
      hold (a:=a-1) (s:=s) (fun i l r => h _ (by omega) (by omega)),
      show a-1-2*↑s=a-2*↑(s+1)+1 by omega,one,e,parity.succ]
    simp [localRule]

theorem Empty.data (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    ray x s (a-4)=(x (a-↑(2*s)-4) ^^ parity s) := by
  have p : x (a-4-2*↑s+1)=true := by rwa [show a-4-2*↑s+1=a-↑(2*s)-3 by omega]
  rw [swing (x:=x) (a:=a-4) (s:=s) (fun i l r => h _ (by omega) (by omega)) p,
    show a-4-2*↑s=a-↑(2*s)-4 by omega]

theorem Empty.ready (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    ray x (s+1) (a-2) = !(x (a-↑(2*s)-4) ^^ parity s) := by
  rw [advance,show a-2-2=a-4 by omega,show a-2-1=a-3 by omega,h.data hit,h.first,hit]
  simp [localRule]

/-- At any distance. The datum and both latch bits are independent. -/
theorem Empty.receive (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    ray x (s+2) a=(x (a-↑(2*s)-4) ^^ parity s) := by
  rw [h.contact hit,h.ready hit,Bool.not_not]

def Alarm (x : Row) (a : Int) (t : Nat) :=
  ray x (t+1) (a-1) ≠ ray x t (a-1)

theorem Empty.arrival (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    Alarm x a s ∧ (∀ t, t<s → ¬Alarm x a t) ∧
    (∀ t, t≤s → ray x (t+1) a=(x (a-1) || x a)) ∧
    ray x (s+2) a=(x (a-↑(2*s)-4) ^^ parity s) := by
  refine ⟨?_,?_,fun _ lt => (h.short lt).read,h.receive hit⟩
  · rw [Alarm,h.marker,hit,h.wait.1];simp
  intro t lt
  simp [Alarm,(h.short lt).wait.1,(h.short (Nat.le_of_lt lt)).wait.1]

theorem silent (h : ∀ i≤a-2, x i=false) (t : Nat) :
    ¬Alarm x a t ∧ ray x (t+1) a=(x (a-1) || x a) := by
  have e (s : Nat) : Empty x a s := fun i _ hi => h _ hi
  exact ⟨by simp [Alarm,(e t).wait.1,(e (t+1)).wait.1],(e t).read⟩

end Rule30.Transit.Stream
