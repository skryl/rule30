import Rule30.DoubleRelayBobbinTrackSoloFenceReefInstall

/-! A fifteen-state observer takes the first two consecutive zeros as a trigger, skips ten samples, and commits the following bit. It receives only a single unedited column. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply

/-- Fifteen states. Each transition consumes one raw bit at site zero.
No command count, distance, start phase or elapsed time is supplied. -/
inductive Listener
  | pending (low : Bool)
  | countdown (remaining : Fin 11)
  | done (answer : Bool)
  deriving DecidableEq,Repr
open Listener

def accept : Listener → Bool → Listener
  | pending p,b => if p && !b then countdown 10 else pending (!b)
  | countdown r,b => if h : r.val=0 then done b else countdown ⟨r.val-1,by omega⟩
  | done a,_ => done a

def listen (x : Row) : Nat → Listener
  | 0 => pending false
  | i+1 => accept (listen x i) (run x i 0)

/-- A specification by a finite prefix of just one column. -/
def reads (x : Row) (b : Bool) := ∃t,First x t ∧ run x (t+12) 0=b

variable {x : Row} {t : Nat}

theorem pending_at (h : First x t) (i : Nat) (l : i≤t) :
    listen x (i+1)=pending (!run x i 0) := by
  induction i with
  | zero => simp [listen,accept]
  | succ i ih =>
    rw [listen,ih (by omega),accept]
    have f := h.2 i (by omega)
    cases a : run x i 0 <;> cases b : run x (i+1) 0 <;> simp
    exact f ⟨a,b⟩

theorem armed (h : First x t) : listen x (t+2)=countdown 10 := by
  rw [show t+2=t+1+1 by omega,listen,pending_at h t (by omega),h.1.1,h.1.2]
  rfl

theorem waiting (h : First x t) (k : Nat) (r : k≤10) :
    listen x (t+2+k)=countdown ⟨10-k,by omega⟩ := by
  induction k with
  | zero => exact armed h
  | succ k ih =>
    rw [←Nat.add_assoc,listen,ih (by omega),accept]
    split
    · rename_i a
      change 10-k=0 at a
      omega
    congr 2

theorem latched (h : First x t) (j : Nat) :
    listen x (t+13+j)=done (run x (t+12) 0) := by
  induction j with
  | zero =>
    rw [show t+13+0=t+2+10+1 by omega,listen,waiting h 10 (by decide)]
    rfl
  | succ j ih => rw [←Nat.add_assoc,listen,ih];rfl

theorem decision (h : First x t) (b : Bool) (k : Nat) :
    listen x k=done b ↔ t+13≤k ∧ run x (t+12) 0=b := by
  by_cases g : t+13≤k
  · rw [show k=t+13+(k-(t+13)) by omega,latched h]
    simp
  apply iff_of_false _ (by omega)
  intro q
  by_cases f : t+2≤k
  · rw [show k=t+2+(k-(t+2)) by omega,waiting h _ (by omega)] at q
    contradiction
  cases k with
  | zero => rw [listen] at q;contradiction
  | succ k =>
    rw [pending_at h k (by omega)] at q
    contradiction

variable {fs : Script.Maps}

theorem Equipped.reply (h : Equipped fs x) (b : Bool) : reads x b ↔ output fs x=b := by
  constructor
  · rintro ⟨t,a,f⟩
    have g : t=call fs := by
      rcases Nat.lt_trichotomy t (call fs) with e|e|e
      · exact False.elim (h.first.2 _ e a.1)
      · exact e
      exact False.elim (a.2 _ e h.first.1)
    rwa [g,h.read] at f
  exact fun e=>⟨_,h.first,h.read.trans e⟩

theorem Equipped.listen (h : Equipped fs x) (b : Bool) (k : Nat) :
    Reply.listen x k=done b ↔ call fs+13≤k ∧ output fs x=b := by
  rw [decision h.first,h.read]

theorem arbitrary (fs : Script.Maps) (y : Row) (b : Bool) :
    reads (board fs y) b ↔ Script.verdict fs (result y (launch fs))=b := by
  rw [(installed fs y).reply,original]
  rfl

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
