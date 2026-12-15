import Rule30.CompassGrowthCounterDelayClock

/-!
Every finite program has an odd-size presentation. Add one
unreachable HALT only when needed. On all original labels this
changes neither instruction kind, destination nor register values.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay.Pad
open Two (Instr)
open Clock (Crop Stream)
open Clock.Walker (fire)

def last (k : Nat) := k+k%2

theorem even (k : Nat) : last k%2=0 := by unfold last;omega

variable {k : Nat}

def label (q : Label k) : Label (last k) := ⟨q.val,by
  have := q.isLt
  unfold last
  omega⟩

def convert : Instr (Label k) → Instr (Label (last k))
  | .incX q => .incX (label q)
  | .incY q => .incY (label q)
  | .decX n z => .decX (label n) (label z)
  | .decY n z => .decY (label n) (label z)
  | .halt => .halt

variable (p : Program k) (c : State k)

def program : Program (last k) := fun a =>
  if h : a.val<k+1 then convert (p ⟨a.val,h⟩) else .halt

def save : State (last k) := ⟨label c.pc,c.x,c.y⟩

theorem fetched : program p (save c).pc=convert (p c.pc) := by
  simp [program,save,label,c.pc.isLt]

theorem step : Two.step (program p) (save c)=save (Two.step p c) := by
  rw [Two.step,fetched,Two.step]
  cases p c.pc <;> simp only [convert,save] <;> first | rfl | split <;> rfl

theorem stopped : Two.stopped (program p) (save c) ↔ Two.stopped p c := by
  rw [Two.stopped,fetched,Two.stopped]
  cases p c.pc <;> simp [convert]

theorem path (i : Nat) : source (program p) (save c) i=save (source p c i) := by
  unfold source
  induction i generalizing c with
  | zero => rfl
  | succ i ih => rw [iterateSource,step,ih,iterateSource]

variable (n : Nat) (b : Bool) {s : Nat → Crop}

def input := Delay.input (program p) (save c) n b

theorem exact (a : Stream s (code.row (input p c n b))) (t : Nat) :
    fire (s t) (Clock.Walker.track s t)=true ↔
      ∃ i, t=tick (program p) (save c) n b i ∧ Two.stopped p (source p c i) := by
  rw [Delay.exact (program p) (save c) n b (even _) a]
  simp only [path,stopped]

theorem equivalent (a : Stream s (code.row (input p c n b))) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t, fire (s t) (Clock.Walker.track s t)=true := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(exact p c n b a _).mpr ⟨i,rfl,h⟩⟩
  rintro ⟨t,y⟩
  obtain ⟨i,_,h⟩ := (exact p c n b a t).mp y
  exact ⟨i,h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay.Pad
