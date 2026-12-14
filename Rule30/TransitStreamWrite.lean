import Rule30.TransitStreamRead

/-!
Two independent remote bits meet an old marker. At first contact
one of the remote bits becomes a control and the other is the write
target. With the old latch set, the two controls survive the write
as literal neighbors of the result. No return-time hypothesis.
-/
namespace Rule30.Transit.Stream
open Carrier (ray advance)

variable {x : Row} {a : Int} {s : Nat}

def control (x : Row) (a : Int) (s : Nat) := x (a-↑(2*s)-4) ^^ parity s
def target (x : Row) (a : Int) (s : Nat) := x (a-↑(2*s)-5) ^^ parity s

theorem charge (h : ∀ i, a-2*↑s+2<i → i≤a → x i=false)
    (one : x (a-2*↑s+2)=true) :
    ray x s a=(x (a-2*↑s) ^^ parity s) := by
  induction s generalizing a with
  | zero => simp [ray,run,parity]
  | succ s ih =>
    have e : a-2-2*↑s=a-2*↑(s+1) := by omega
    have z : ray x s a=true := by
      rw [hold (x:=x) (a:=a) (s:=s) (fun i l r => h _ (by omega) r)]
      rwa [show a-2*↑s=a-2*↑(s+1)+2 by omega]
    rw [advance,ih (a:=a-2) (fun i l r => h _ (by omega) (by omega)) (by rwa [e]),
      z,e,parity.succ]
    simp [localRule]

theorem Empty.charged (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    ray x (s+1) (a-3) = !target x a s := by
  have p : x (a-3-2*↑(s+1)+2)=true := by
    rwa [show a-3-2*↑(s+1)+2=a-↑(2*s)-3 by omega]
  rw [charge (x:=x) (s:=s+1) (a:=a-3) (fun i l r => h _ (by omega) (by omega)) p,
    show a-3-2*↑(s+1)=a-↑(2*s)-5 by omega,parity.succ]
  simp [target]

theorem Empty.write (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    ray x (s+2) (a-1) = (target x a s ^^ (control x a s && x (a-1))) := by
  rw [advance,show a-1-2=a-3 by omega,show a-1-1=a-2 by omega,
    h.charged hit,h.ready hit,h.marker,hit]
  exact (show ∀ b c v : Bool,
    localRule (!b) (!c) (true ^^ v)=(b ^^ (c && v)) by decide) _ _ _

theorem Empty.keep (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) (high : x a=true) :
    ray x (s+2) (a+1)=x (a-1) := by
  rw [advance,show a+1-2=a-1 by omega,show a+1-1=a by omega,
    h.marker,hit,h.read,high]
  simp [localRule]

/-- At even s all three cells constitute an ordinary Toffoli output.
The computed result now occupies the physical marker position. -/
theorem Empty.gate (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) (high : x a=true) :
    ray x (s+2) (a-1) = (target x a s ^^ (control x a s && x (a-1))) ∧
    ray x (s+2) a=control x a s ∧
    ray x (s+2) (a+1)=x (a-1) :=
  ⟨h.write hit,h.receive hit,h.keep hit high⟩

end Rule30.Transit.Stream
