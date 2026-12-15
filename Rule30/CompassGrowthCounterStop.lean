import Rule30.CompassGrowthCounterRead

/-!
A stopping two-counter machine. Alternate the Y-test labels on
successful decrements. Arriving empty at the odd test halts.
Arriving empty at the even test starts an X transfer. The X tests
alternate as well, so every completed round returns to even.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Two (Config Instr)

inductive PC where
  | test (out parity : Bool)
  | put (out parity : Bool)
  | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .test true b => .decX (.put true (!b)) (.test false b)
  | .test false b => .decY (.put false (!b)) (if b then .stop else .test true false)
  | .put true b => .incY (.test true b)
  | .put false b => .incX (.test false b)
  | .stop => .halt

def initial (x y : Nat) : Config PC := ⟨.test false false,x,y⟩
def odd (k : Nat) := decide (k%2=1)

theorem odd_succ (k : Nat) : odd (k+1)=(!odd k) := by
  by_cases e : k%2=1
  · simp [odd,e,show (k+1)%2≠1 by omega]
  simp [odd,e,show (k+1)%2=1 by omega]

/-- At an INC, the parity specifies the next test. The argument
low is the complement of the physical auxiliary bit. -/
def state (out low mid : Bool) (sender got : Nat) : Config PC :=
  let b := if out then odd got ^^ mid else low ^^ odd sender
  let pc := if mid then PC.put out b else PC.test out b
  if out then ⟨pc,sender,got⟩ else ⟨pc,got,sender⟩

theorem decrease (o low : Bool) (a b : Nat) :
    Two.step program (state o low false (a+1) b)=state o low true a b := by
  cases o <;> simp [state,Two.step,program,odd_succ]

theorem increase (o low : Bool) (a b : Nat) :
    Two.step program (state o low true a b)=state o low false a (b+1) := by
  cases o <;> simp [state,Two.step,program,odd_succ]

inductive Visit where
  | move (j : Nat) (out : Bool) (age : Nat)
  | stop
  deriving DecidableEq, Repr

variable (q : Track) (y : Nat)

def beginAt (x : Nat) := Visit.move 0 false (q.start 0+2*x)

def Valid : Visit → Prop
  | .move j o s => q.start 0≤s ∧ s≤q.finish 0 ∧
      (odd y=true → j=0 ∧ o=false)
  | .stop => odd y=true

def report : Visit → Config PC
  | .move _ o s => state o (odd y) (odd (s-q.start 0))
      ((q.finish 0-s)/2) ((s-q.start 0)/2)
  | .stop => ⟨.stop,q.n,0⟩

def next : Visit → Visit
  | .move j o s =>
    if s=q.finish 0 then
      if o then .move (j+1) false (q.start 0)
      else if odd y then .stop else .move j true (q.start 0)
    else .move j o (s+1)
  | .stop => .stop

def Active : Visit → Prop
  | .move .. => True
  | .stop => False

theorem stopped (p : Visit) : Two.stopped program (report q y p) ↔ ¬Active p := by
  cases p with
  | stop => exact ⟨fun _ => id,fun _ => rfl⟩
  | move j o s =>
    cases o <;> cases b : odd (s-q.start 0) <;>
      simp [Active,Two.stopped,report,state,b,program]

theorem installed (x : Nat) (e : q.n=x+y) :
    Valid q y (beginAt q x) ∧ report q y (beginAt q x)=initial x y := by
  have f := q.size 0
  have g : (q.finish 0-(q.start 0+2*x))/2=y := by omega
  simp [beginAt,Valid,report,state,g,initial,Nat.add_sub_cancel_left,odd]
  omega

theorem fresh {p : Visit} (h : Valid q y p) : Valid q y (next q y p) := by
  cases p with
  | stop => exact h
  | move j o s =>
    have f := (q.bounds 0).2.1
    simp only [Valid] at h
    rw [next]
    split
    · split
      · exact ⟨Nat.le_refl _,f,fun u => by have := h.2.2 u;simp_all⟩
      split
      · assumption
      exact ⟨Nat.le_refl _,f,fun u => by contradiction⟩
    exact ⟨by omega,by omega,h.2.2⟩

theorem instruction {p : Visit} (h : Valid q y p) :
    report q y (next q y p)=Two.step program (report q y p) := by
  cases p with
  | stop => rfl
  | move j o s =>
    have f := q.size 0
    simp only [Valid] at h
    rw [next]
    split
    · rename_i e
      subst s
      have a : (q.finish 0-q.start 0)/2=q.n := by omega
      have b : odd (q.finish 0-q.start 0)=false := decide_eq_false (by omega)
      cases o
      · cases g : odd y <;> simp [report,a,b,g,state,Two.step,program,show odd 0=false by rfl]
      have g : odd y=false := by cases e : odd y; rfl; exact (h.2.2 e).2
      simp [report,a,b,g,state,Two.step,program,show odd 0=false by rfl]
    have u : s+1-q.start 0=s-q.start 0+1 := by omega
    rw [report,report,u,odd_succ]
    cases g : odd (s-q.start 0)
    · have a : (s-q.start 0)%2≠1 := of_decide_eq_false g
      rw [show (q.finish 0-s)/2=(q.finish 0-(s+1))/2+1 by omega,
        show (s-q.start 0+1)/2=(s-q.start 0)/2 by omega,decrease]
      rfl
    have a : (s-q.start 0)%2=1 := of_decide_eq_true g
    rw [show (q.finish 0-s)/2=(q.finish 0-(s+1))/2 by omega,
      show (s-q.start 0+1)/2=(s-q.start 0)/2+1 by omega,increase]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
