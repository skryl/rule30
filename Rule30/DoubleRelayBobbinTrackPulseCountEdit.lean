import Rule30.DoubleRelayBobbinTrackPulseCountPlan

/-! Each operation has two independently replaceable generated
bits. An empty choice at every site is ordinary Rule 30. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock)
set_option Elab.async false

abbrev Edit := Option Bool × Option Bool
abbrev Edits := Nat → Edit
def noneAt : Edit := (none,none)
def clean : Edits := fun _ => noneAt

def change (w : Stock) (f : Edits) (t : Nat) : Edit :=
  if (w (t/560)).isSome then
    if t%560=506 then ((f (t/560)).1,none)
    else if t%560=535 then (none,(f (t/560)).2)
    else noneAt
  else noneAt

def put (i : Nat) (v : Option Bool) (x : Row) :=
  match v with
  | none => x
  | some b => fun j => if j=i+1 then b else x j

def patch (e : Edit) (x : Row) := put 2 e.1 (put 3 e.2 x)

def trace (w : Stock) (x : Row) (f : Edits) : Nat → Row
  | 0 => x
  | t+1 => patch (change w f (t+1)) (step (trace w x f t))

theorem ordinary (w : Stock) (x : Row) : trace w x clean=run x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    have z : change w clean (t+1)=noneAt := by
      simp [change,clean,noneAt]
    rw [trace,z,ih,run]
    rfl

theorem away (w : Stock) (x : Row) (f : Edits) (t : Nat) (i : Int)
    (a : i≠3 ∨ (t+1)%560≠506) (b : i≠4 ∨ (t+1)%560≠535) :
    trace w x f (t+1) i=step (trace w x f t) i := by
  rw [trace,change]
  split
  · split
    · next h =>
      have z : i≠3 := by omega
      cases (f ((t+1)/560)).1 <;> simp [patch,put,z]
    split
    · next h =>
      have z : i≠4 := by omega
      cases (f ((t+1)/560)).2 <;> simp [patch,put,z]
    rfl
  rfl

theorem lower (w : Stock) (x : Row) (f : Edits) (t : Nat) (i : Int) (l : i≤2) :
    trace w x f (t+1) i=step (trace w x f t) i :=
  away w x f t i (Or.inl (by omega)) (Or.inl (by omega))

def localChange (e : Edit) (i : Nat) : Edit :=
  if i=45 then (e.1,none) else if i=74 then (none,e.2) else noneAt

theorem inside {w : Stock} {n i : Nat} {q : Pair} (g : w n=some q)
    (f : Edits) (l : i<99) :
    change w f (start n+i+1)=localChange (f n) i := by
  rw [change,show (start n+i+1)/560=n by unfold start;omega,g,
    show (start n+i+1)%560=460+i+1 by unfold start;omega]
  simp [localChange,show (460+i+1=506)=(i=45) by apply propext;omega,
    show (460+i+1=535)=(i=74) by apply propext;omega]

def seed := 2*((2^100-1)/3)

theorem fresh {X : Nat → Row} {t : Nat} (g : Slot.High X t 50) :
    Packet.Has (X t) 1 100 seed := by
  have f (k : Nat) (e : k<50) := Slot.freeze (t:=t) (n:=k)
    (show Slot.High X t (k+1) from ⟨by have := g.1;omega,
      fun s l r => g.2 s (by omega) r⟩)
  intro i l
  rw [show seed.testBit i=decide (i%2=1) from
    (by decide +kernel : ∀j : Fin 100,seed.testBit j.val=decide (j.val%2=1)) ⟨i,l⟩]
  have p := f (i/2) (by omega)
  by_cases h : i%2=1
  · rw [decide_eq_true h,show (1:Int)+i=2*↑(i/2)+2 by omega,p.2]
  rw [decide_eq_false h,show (1:Int)+i=2*↑(i/2)+1 by omega,p.1]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
