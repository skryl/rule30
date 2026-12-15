import Rule30.ForwardLoomBlinkWindow

/-! A zero at a command produces no change on the selected ray.
A one makes a falling or rising edge according to a supplied rule.
This rule can be the mark phase. -/
namespace Rule30.ForwardLoom.Blink
open Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)

def falling (x : Row) (r : Int) := x (r-2)=true ∧ step x (r-1)=false
def rising (x : Row) (r : Int) := x (r-2)=false ∧ step x (r-1)=true
def signed (f : Nat → Bool) : Plan := ⟨true,f⟩
def flat (f : Glass.Rule) : Plan := ⟨false, fun i => f i false⟩

variable {p : Plan} {a c : Clock} {i : Nat} {r : Int}
  {x : Row} {b : Bool} {v : Word}

theorem Entry.update (h : Entry p i b x r) : step x (r-1)=(x (r-2) ^^ b) := by
  rw [step,show r-1-1=r-2 by omega,Int.sub_add_cancel,h.head,localRule]
  cases b
  · rw [h.guard rfl];rfl
  simp

theorem Entry.active (h : Entry p i b x r) :
    step x (r-1)≠x (r-2) ↔ b=true := by
  rw [h.update]
  cases x (r-2) <;> cases b <;> decide

theorem edges {f : Nat → Bool} (h : Entry (signed f) i b x r) :
    (falling x r ↔ b=true ∧ f i=true) ∧ (rising x r ↔ b=true ∧ f i=false) := by
  rw [falling,rising,h.update]
  cases b
  · cases x (r-2) <;> simp
  have e : x (r-2)=f i := h.driven rfl
  rw [e]
  cases f i <;> decide

def lag (a : Clock) (f : Glass.Rule) (i : Nat) :=
  (a.row (launch (3*i) [true]) (slot a i-2) ^^ f i true).toNat

theorem short (a : Clock) (f : Glass.Rule) (i : Nat) : lag a f i≤1 := by
  unfold lag
  cases (_ ^^ _) <;> decide

theorem single {f : Glass.Rule} (h : Window c a i) (t : Built (flat f) a i)
    {n : Nat} (e : c.E+n=launch (3*i) (b::v)) :
    let u := c.P*n+lag a f i
    run c.x u (slot c i+↑u-2)=f i b := by
  let x := run c.x (c.P*n)
  let r := slot c i+↑(c.P*n:Nat)
  have z : Entry (flat f) i b x r := h.live t e
  have g : x (r-2)=a.row (launch (3*i) [b]) (slot a i-2) :=
    h.run e (by omega) (by omega)
  have u : (if lag a f i=0 then x (r-2) else step x (r-1))=f i b := by
    rw [z.update]
    cases b
    · have d : x (r-2)=f i false := z.driven rfl
      simp [d]
    rw [g,lag]
    cases a.row (launch (3*i) [true]) (slot a i-2) <;> cases f i true <;> decide
  have := short a f i
  obtain d|d : lag a f i=0 ∨ lag a f i=1 := by omega
  · dsimp only
    rw [d,Nat.add_zero]
    rw [if_pos d] at u
    exact u
  dsimp only
  rw [d,show slot c i+↑(c.P*n+1:Nat)-2=r-1 by unfold r;omega,run]
  rw [if_neg (by omega)] at u
  exact u

end Rule30.ForwardLoom.Blink
