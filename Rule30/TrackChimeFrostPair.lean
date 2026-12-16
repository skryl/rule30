import Rule30.TrackChimeFrostMachine

/-! At tick n+i and site n−i two adjacent raw voltage inputs
are consumed, east one first. The two registers move one step
east. The message moves one step west, carrying its own alarm bit.
The binary projection never sees this extra state. -/
namespace Rule30.TrackChime.Frost
open HiddenTile.Ivy.Fifo (Word)
open Slate (Cell Message)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Bank (p : CTS.Program) := Cell p × Cell p
abbrev Mail (p : CTS.Program) := Message p × Bool

theorem small (p : CTS.Program) : Fabric.Small (Bank p × Mail p) := inferInstance

def cross {p : CTS.Program} (s : Bank p) (m : Mail p) (right left : Bool) :
    Bank p × Mail p :=
  let a := Slate.advance s.1 m.1 right
  let b := Slate.advance s.2 a.2.1 left
  ((a.1,b.1),b.2.1,m.2 || a.2.2 || b.2.2)

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

def sent (n : Nat) : Nat → Bool
  | 0 => false
  | j+1 => sent n j || fire p w j n

def bank (n i : Nat) : Bank p := (box p w (2*i) n,box p w (2*i+1) n)
def mail (n i : Nat) : Mail p := (msg p w (2*i) n,sent p w n (2*i))

theorem cleared (i : Nat) : bank p w 0 i=(blankCell p,blankCell p) := rfl
theorem entry (n : Nat) : mail p w n 0=(boot p w n,false) := rfl

theorem right (n i : Nat) :
    bit p w (2*i) n=run (row p w) (n+i) (↑n-↑i) := by
  rw [bit,sample,show 2*i/2=i by omega,show 2*i%2=0 by omega]
  simp

theorem left (n i : Nat) :
    bit p w (2*i+1) n=run (row p w) (n+i) (↑n-↑i-1) := by
  rw [bit,sample,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  rfl

theorem localStep (n i : Nat) :
    cross (bank p w n i) (mail p w n i)
      (run (row p w) (n+i) (↑n-↑i)) (run (row p w) (n+i) (↑n-↑i-1))=
      (bank p w (n+1) i,mail p w n (i+1)) := by
  rw [←right,←left]
  simp only [cross,bank,mail,state,show 2*(i+1)=2*i+1+1 by omega]
  rfl

/-- Before reaching site zero the trial has visited every ray that
could possibly set its alarm. -/
theorem inTime (n j : Nat) (h : fire p w j n=true) : j+15≤2*n := by
  obtain ⟨r,b,e,f,g⟩ := (fired _ _ _ _).mp (actual _ _ _ _ h)
  have x := (range p w (Divider.origin p w+r)).2
  rw [←positions] at x
  change Divider.origin p w+addr p w r≤limit p w (Divider.origin p w+r) at x
  have y := Nat.le_mul_of_pos_right (2^(Divider.origin p w+r)) (show 0<b by omega)
  have := size p w
  unfold limit at x
  omega

theorem history (n j : Nat) : sent p w n j=true ↔ ∃k,k<j ∧ fire p w k n=true := by
  induction j with
  | zero => simp [sent]
  | succ j ih =>
    rw [sent,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,l,e⟩|e)
      · exact ⟨k,by omega,e⟩
      exact ⟨_,by omega,e⟩
    rintro ⟨k,l,e⟩
    by_cases v : k=j
    · rw [v] at e;exact .inr e
    exact .inl ⟨_,by omega,e⟩

/-- At site zero the mail for n arrives at exactly tick 2n.
On the intervening ticks there is no incoming message. -/
def listen (t : Nat) := decide (t%2=0) && (mail p w (t/2) (t/2)).2

theorem arrived (n : Nat) :
    listen p w (2*n)=true ↔ ∃j,fire p w j n=true := by
  rw [listen,show 2*n%2=0 by omega,show 2*n/2=n by omega,decide_eq_true rfl,Bool.true_and]
  change sent p w n (2*n)=true ↔ _
  rw [history]
  exact ⟨fun ⟨j,_,a⟩ => ⟨j,a⟩,fun ⟨j,a⟩ => ⟨j,by have := inTime _ _ _ _ a;omega,a⟩⟩

theorem observed (t : Nat) :
    listen p w t=true ↔ ∃n j,t=2*n ∧ Slate.fire p w j n=true := by
  constructor
  · intro h
    have e : t%2=0 := of_decide_eq_true (((Bool.and_eq_true _ _).mp h).1)
    have r : t=2*(t/2) := by omega
    rw [r,arrived,emitted] at h
    obtain ⟨j,g⟩ := h
    exact ⟨_,_,r,g⟩
  rintro ⟨n,j,rfl,g⟩
  rw [arrived,emitted]
  exact ⟨j,g⟩

end Rule30.TrackChime.Frost
