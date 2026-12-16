import Rule30.TagRelayApexPinRetryCode

/-! The four payload sites are sampled on the same physical column.
Its next sample is the receiver's decision. No initial command depends
on delivery. The source keeps transmitting after an unsuccessful read. -/
namespace Rule30.TagRelay.Apex.Pin.Retry
open HiddenTile.Holly.Home.Sixteen (Ready)
open Serial (Edits)

def Prepared (x : Row) (b : Bool) :=
  Ready x (Serial.tape relay 0) (encode (source b))

def input (b : Bool) := Serial.start relay (source b)
def tick (i : Nat) := 541959*i+440031
def pin (x : Row) (i : Nat) := run x (tick i) 42512
def sent (x : Row) (e : Edits) (i : Nat) := Serial.read (Serial.frame x e i)
def delivered (x : Row) (e : Edits) (i : Nat) :=
  Serial.applyAt (Serial.frame x e i) (e i) 42512
def passed (x : Row) (e : Edits) (n : Nat) := sent x e (5*n+4)

variable {x : Row} {b : Bool} {e : Edits}

theorem prepared (b : Bool) : Prepared (input b) b := Serial.installed relay _

theorem emit (g : Prepared x b) (e : Edits) :
    sent x e=generated (source b) e := funext (Serial.signal g e)

theorem get (g : Prepared x b) (e : Edits) :
    delivered x e=received (source b) e := by
  funext i
  rw [delivered,Serial.applyAt,write,replace,if_pos rfl,Serial.signal g]
  rfl

theorem check (g : Prepared x b) (e : Edits) (n : Nat) :
    passed x e n=true ↔ block (delivered x e) n=flag := by
  rw [passed,emit g,get g,(frame _ _ _).2.2.1,hit,decide_eq_true_eq]

theorem line (g : Prepared x b) (e : Edits) (n : Nat) :
    block (sent x e) (n+1)=if fired b e then flag else data false := by
  rw [emit g,retry]

theorem accepted (g : Prepared x b) (l : Erasures e) (n : Nat) :
    passed x e n=true ↔
      0<n ∧ fired b e=true ∧ e (5*n+1)=none ∧ e (5*n+2)=none := by
  rw [passed,emit g,accepts _ l]

theorem reject (g : Prepared x false) (l : Erasures e) (n : Nat) :
    passed x e n=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,accepted g l]
  simp [fired]

theorem raw (x : Row) : sent x Serial.quiet=pin x := by
  funext i
  rw [sent,Serial.raw,Serial.read,←run_add]
  rfl

theorem ordinary (g : Prepared x b) :
    block (pin x) 0=data b ∧ pin x 4=false := by
  have l : Erasures Serial.quiet := fun _ => by simp [Serial.quiet]
  constructor
  · rw [←raw,emit g,first]
  rw [←raw]
  change passed x Serial.quiet 0=false
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,accepted g l]
  omega

theorem train (g : Prepared x b) (n : Nat) :
    block (pin x) (n+1)=(if b then flag else data false) ∧
    pin x (5*(n+1)+4)=b := by
  have l : Erasures Serial.quiet := fun _ => by simp [Serial.quiet]
  rw [←raw]
  constructor
  · rw [line g]
    cases b <;> rfl
  change passed x Serial.quiet (n+1)=b
  apply Bool.eq_iff_iff.mpr
  rw [accepted g l]
  simp [fired,Serial.quiet]

theorem after_loss (g : Prepared x true) (l : Erasures e) (start : e 0=none) (n : Nat) :
    block (sent x e) (n+1)=flag ∧
    (passed x e (n+1)=true ↔ e (5*n+6)=none ∧ e (5*n+7)=none) := by
  have a : fired true e=true := by rw [fired,start];rfl
  rw [line g,a,accepted g l,a,show 5*(n+1)+1=5*n+6 by omega,show 5*(n+1)+2=5*n+7 by omega]
  simp

theorem recurring (g : Prepared x true) (l : Erasures e) (start : e 0=none)
    (s : ∀n,∃k,n≤k ∧ e (5*k+6)=none ∧ e (5*k+7)=none) (n : Nat) :
    ∃k,n<k ∧ passed x e k=true := by
  obtain ⟨k,u,r⟩ := s n
  exact ⟨k+1,by omega,(after_loss g l start k).2.mpr r⟩

end Rule30.TagRelay.Apex.Pin.Retry
