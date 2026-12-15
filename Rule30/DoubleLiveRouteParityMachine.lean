import Rule30.DoubleLiveRouteParityClock

/-!
The controller is one bit. Every completed pair toggles it. A
successful even transfer selects fast reload precisely when the
mode and the new bit are both high. At an odd transfer the final
controller decides acceptance. Neither outcome is a program input.
-/
namespace Rule30.Two.Scale.Switch
open Halve (side used swap_side)

abbrev Label := PC 1 Bool

def table (mode : Bool) : Table Bool := ⟨Bool.not,fun q => mode && q⟩

def miss (mode s fresh half q : Bool) : Label :=
  if half then (if q then .stop else .reject)
  else if fresh then .reject else .test (!s) (mode && q) true false q

def program (mode : Bool) : Label → Instr Label
  | .test s f fresh half q =>
    let a := hit 1 s f fresh half q
    let b := miss mode s fresh half q
    if s then .decY a b else .decX a b
  | pc => Scale.program 1 (table mode) pc

def check (mode : Bool) (k d x y : Nat) (r : Bool) :=
  Scale.test 1 k (fast mode k d) (bit k d y) x y r

def add (mode : Bool) (k d x y : Nat) (i : Fin (rate 1 (fast mode k d))) :=
  credit 1 k (fast mode k d) (bit k d y) x y i

variable {mode : Bool} {m n k d x y : Nat} {z : Row} {s : Config Label} {r : Bool}

private theorem taken (s f fresh half q : Bool) (x y : Nat) :
    step (program mode) (orient s (.test s f fresh half q) (x+1) y)=
      orient s (hit 1 s f fresh half q) x y := by
  cases s <;> simp [step,program,orient]

private theorem empty (s f fresh half q : Bool) (y : Nat) :
    step (program mode) (orient s (.test s f fresh half q) 0 y)=
      orient s (miss mode s fresh half q) 0 y := by
  cases s <;> rfl

private theorem received (s f q : Bool) (i : Fin (rate 1 f)) (x y : Nat) :
    step (program mode) (orient s (.inc s f q i) x y)=
      orient s (pay 1 (table mode) s f q i) x (y+1) := by
  cases s <;> rfl

inductive Rel (mode : Bool) : Config Label → Row → Prop where
  | test {m n k d x y r z} (a : At mode m n k d x (used y r) z) :
      Rel mode (check mode k d x y r) (run z (time mode m k (used y r)))
  | inc {m n k d x y z} {i : Fin (rate 1 (fast mode k d))}
      (a : At mode m n k d (x+1) (2*y+1) z) :
      Rel mode (add mode k d x y i) (run z (time mode m k (2*y+1)+1+i.val))
  | reject {x y z} (a : ¬Halve.alarm.eventually z) : Rel mode ⟨.reject,x,y⟩ z
  | stop {x y z} (a : Halve.alarm.fires z) : Rel mode ⟨.stop,x,y⟩ z

def Next (mode : Bool) (s : Config Label) (z : Row) :=
  ∃ t : Nat, 0<t ∧ Rel mode (step (program mode) s) (run z t) ∧
    ∀ j<t, ¬Halve.alarm.fires (run z j)

theorem live (h : Rel mode s z) :
    match program mode s.pc with
    | .decX _ _ => positive z=decide (0<s.x)
    | .decY _ _ => positive z=decide (0<s.y)
    | _ => True := by
  cases h with
  | @test m n k d x y r z a =>
    cases e : side k <;> simp only [check,Scale.test,orient,e,program,if_true,
      Bool.false_eq_true,if_false] <;> exact a.test
  | @inc m n k d x y z i a =>
    cases e : side k <;> simp [add,credit,orient,e,program,Scale.program]
  | _ => trivial

theorem debit (a : At mode m n k d (x+1) (used y r) z) :
    Next mode (check mode k d (x+1) y r) (run z (time mode m k (used y r))) := by
  rw [Next,check,Scale.test,taken]
  have l := a.space (fast mode k d)
  have g := rate_pos 1 (fast mode k d)
  cases r with
  | false =>
    refine ⟨unitTime mode m k,by omega,?_,a.moving⟩
    rw [← run_add,← distance]
    exact .test (r:=true) a.debit
  | true =>
    refine ⟨1,by decide,?_,fun t b => a.moving t (by omega)⟩
    rw [← run_add]
    exact .inc (i:=⟨0,rate_pos _ _⟩) a

theorem earn (a : At mode m n k d (x+1) (2*y+1) z) (i : Fin (rate 1 (fast mode k d))) :
    Next mode (add mode k d x y i) (run z (time mode m k (2*y+1)+1+i.val)) := by
  rw [Next,add,credit,received,pay]
  have g := a.space (fast mode k d)
  have l := i.isLt
  split
  · rename_i h
    refine ⟨1,by decide,?_,?_⟩
    · rw [← run_add,Nat.add_assoc (time _ _ _ _ + 1) i.val 1,
        Nat.add_assoc (rate _ _*y) i.val 1]
      exact .inc (i:=⟨i.val+1,h⟩) a
    intro j b
    rw [Nat.add_assoc (time _ _ _ _) 1 i.val,run_add z (time _ _ _ _),
      ← run_add (run z (time _ _ _ _))]
    exact a.moving (1+i.val+j) (by omega)
  have e : i.val+1=rate 1 (fast mode k d) := by omega
  refine ⟨unitTime mode m k-(1+i.val),by omega,?_,?_⟩
  · rw [← run_add,Nat.add_assoc (time _ _ _ _) 1 i.val,Nat.add_assoc (time _ _ _ _) (1+i.val) _,
      Nat.add_sub_of_le (by omega),← distance,Nat.add_assoc (rate _ _*y) i.val 1,e,
      ← Nat.mul_succ,show (table mode).advance (bit k d y)=bit k d (y+1) from
        (bit_next k d y).symm]
    have b := a.debit
    rw [show 2*y+1+1=used (y+1) false by simp [used,Nat.mul_add,Nat.add_assoc]] at b ⊢
    exact .test b
  intro j b
  rw [Nat.add_assoc (time _ _ _ _) 1 i.val,run_add z (time _ _ _ _),
    ← run_add (run z (time _ _ _ _))]
  exact a.moving (1+i.val+j) (by omega)

private theorem rejected (h : ¬Halve.alarm.eventually z) (t : Nat)
    (v : Config Label) (e : v.pc=.reject) :
    ∃ d : Nat, 0<d ∧ Rel mode v (run (run z t) d) ∧
      ∀ j<d, ¬Halve.alarm.fires (run (run z t) j) := by
  cases v with
  | mk pc x y =>
    change pc=.reject at e
    subst pc
    refine ⟨1,by decide,.reject ?_,?_⟩
    · rintro ⟨i,g⟩
      rw [← run_add,← run_add] at g
      exact h ⟨_,g⟩
    intro j _ g
    rw [← run_add] at g
    exact h ⟨_,g⟩

/-- Both exits allow the same physical latency. The controller is
visible at site one in the tick immediately preceding either exit. -/
theorem At.exit (a : At mode m n k d 0 (2*y+1) z) :
    Rel mode (step (program mode) (check mode k d 0 y true))
      (run z (time mode m k (2*y+1)+59)) := by
  rw [check,Scale.test,Switch.empty]
  cases e : bit k d y with
  | true => exact .stop (a.accept e).1
  | false =>
    refine .reject ?_
    rintro ⟨t,g⟩
    rw [← run_add] at g
    exact a.reject e ⟨_,g⟩

theorem zero (a : At mode m n k d 0 (used y r) z) :
    Next mode (check mode k d 0 y r) (run z (time mode m k (used y r))) := by
  cases r with
  | true =>
    have b : At mode m n k d 0 (2*y+1) z := a
    refine ⟨59,by decide,?_,?_⟩
    · rw [← run_add];exact b.exit
    intro j l
    rw [← run_add]
    exact b.early _ (Nat.le_add_right _ _) (by rw [← b.closed];exact Nat.add_lt_add_left l _)
  | false =>
    rw [Next,check,Scale.test,empty]
    cases y with
    | zero => exact rejected a.empty _ _ rfl
    | succ y =>
      have b : At mode m n k d 0 (2*(y+1)) z := a
      obtain ⟨r,c,q⟩ := b.next
      simp only [Nat.succ_ne_zero,decide_false,miss,Bool.false_eq_true,if_false,changeSide]
      rw [← swap_side,q]
      let t := time mode m k (2*(y+1))
      let w := time mode m (k+1) 0
      have l : t<w := b.turn.1
      refine ⟨w-t,by omega,?_,?_⟩
      · rw [← run_add,show time mode m k (used (y+1) false)=t by rfl,
          show t+(w-t)=w by omega]
        have h : Rel mode (check mode (k+1) r (rate 1 (fast mode k d)*(y+1)) 0 false)
            (run z w) := .test c
        simpa only [check,Scale.test,Nat.mul_zero,fast,bit,show odd 0=false by decide,
          Bool.xor_false] using h
      intro j v
      change ¬Halve.alarm.fires (run (run z t) j)
      rw [← run_add]
      exact b.turn.2 (t+j) (Nat.le_add_right _ _) (by change t+j<w;omega)

theorem instruction (h : Rel mode s z) (l : ¬stopped (program mode) s) : Next mode s z := by
  cases h with
  | @test m n k d x y r z a =>
    cases x with
    | zero => exact zero a
    | succ x => exact debit a
  | inc a => exact earn a _
  | reject a => exact rejected a 0 _ rfl
  | stop => exact False.elim (l rfl)

theorem finished (h : Rel mode s z) (l : stopped (program mode) s) :
    Halve.alarm.fires z := by
  cases h with
  | stop a => exact a
  | test =>
    simp only [stopped,check,Scale.test,orient,program] at l
    split at l <;> contradiction
  | inc =>
    simp only [stopped,add,credit,orient,program,Scale.program] at l
    split at l <;> contradiction
  | reject => contradiction

def simulation (mode : Bool) : Realizes (program mode) Halve.alarm where
  Rel := Rel mode
  advance := instruction
  finish h l := ⟨0,finished h l⟩

end Rule30.Two.Scale.Switch
