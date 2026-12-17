import Rule30.ClockRecurrencePeriod

/-!
Every arithmetic operation may be selected from an infinite schedule.
The schedule can be a finite cycle. Flipping a generated operand in
a run with continuing sensitivity reverses every subsequent flag.
-/
namespace Rule30.ClockRecurrence
open ClockPipeline (Instruction change)

abbrev Schedule := Nat → Instruction
def encode (u : Schedule) : Stream := fun i => (u i).stage
def lawful (u : Schedule) := ∀ i b, 0≤(u i).value b

def execute (u : Schedule) (k : Nat) : Nat → Bool → Bool
  | 0, b => b
  | n+1, b => execute u (k+1) n ((u k).flag b)

def Sensitive (p : Stream) := ∀ i, (p i).answer false ≠ (p i).answer true

theorem total {u : Schedule} (h : lawful u) : Total (encode u) :=
  fun i b => ((u i).allowed b).mpr (h i b)

theorem correct (u : Schedule) (k n : Nat) (s : Bool) :
    value (encode u) k n s=execute u k n s := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih => rw [value,execute,ih,encode,Instruction.controls]

theorem physical {u : Schedule} (h : lawful u) (n : Nat) (b : Bool) :
    run (seed (encode u) 0 b) (time (encode u) 0 n) (site (encode u) 0 n)=
      execute u 0 n b := by rw [sample (total h),correct]

variable {p : Stream}

theorem Sensitive.flip (s : Sensitive p) (k n : Nat) (b : Bool) :
    value p k n (!b)= !(value p k n b) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    have e : (p k).answer (!b)= !((p k).answer b) := by
      have h := s k
      cases b <;> cases a : (p k).answer false <;> cases c : (p k).answer true <;>
        simp_all only [Bool.not_true,Bool.not_false,ne_eq,not_true_eq_false]
    rw [value,value,e,ih]

theorem two_paths (a : Total p) (s : Sensitive p) (n m : Nat) (b : Bool) :
    let t := time p 0 n
    let j := site p 0 n
    let x := run (seed p 0 b) t
    let u := time p n m
    let i := site p n m+j
    run (change x j) u i= !(run x u i) := by
  obtain ⟨l,r⟩ := (init p 0 b).run a n
  have q := (l.run a m).2
  rw [r,moved,moved,ClockAlarm.shift,Int.zero_add,ClockAlarm.translate] at q
  have e := changed a 0 n m b
  rw [s.flip] at e
  simp only [Nat.zero_add,seed,if_true] at q e ⊢
  rw [e,q]

def toggle : Instruction := ⟨[(true,[true])],[(false,[true])]⟩
def loop : Stream := encode (fun _ => toggle)

theorem toggles (b : Bool) : toggle.value b=(if b then 2 else 0) ∧
    toggle.flag b=(!b) := by cases b <;> decide

theorem valid : Total loop := by
  apply total
  intro i b
  rw [(toggles b).1]
  split <;> decide

theorem live : Sensitive loop := by
  intro i
  change toggle.stage.answer false ≠ toggle.stage.answer true
  rw [Instruction.controls,Instruction.controls,(toggles false).2,(toggles true).2]
  decide

theorem cyclic : Repeat loop 0 1 := fun _ _ => rfl

theorem units (k : Nat) : (loop k).ticks=21744 ∧ span (loop k)=28277 := by
  change toggle.stage.ticks=21744 ∧ span toggle.stage=28277
  decide

end Rule30.ClockRecurrence
