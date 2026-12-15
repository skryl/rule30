import Rule30.DoubleLiveRouteModClock

/-!
A finite Minsky control with two registers. At a completed pair the
residue advances exactly once, after the last individual increment.
The decision at zero is read from the physical row. The finite
controller and the residue are both reset for the next pass.
-/
namespace Rule30.Two.Scale.Modular
open Halve (side used swap_side)

abbrev Controller (c : Code) := Key c × Phase c
abbrev Label (c : Code) := PC (power c) (Controller c)

def table (c : Code) : Table (Controller c) :=
  ⟨fun q => (q.1,phase c (q.2.val+1)),fun q => c.fast q.1⟩

def miss (c : Code) (s fresh half : Bool) (q : Controller c) : Label c :=
  if half then (if c.accept q.1 q.2 then .stop else .reject)
  else if fresh then .reject
  else
    let v := c.reload q.1 q.2
    .test (!s) (c.fast v) true false (v,phase c 0)

def program (c : Code) : Label c → Instr (Label c)
  | .test s f fresh half q =>
    let a := hit (power c) s f fresh half q
    let b := miss c s fresh half q
    if s then .decY a b else .decX a b
  | pc => Scale.program (power c) (table c) pc

def control (c : Code) (k d y : Nat) : Controller c := (key c k d,phase c y)

theorem turn (c : Code) (k d y : Nat) :
    (table c).advance (control c k d y)=control c k d (y+1) := by
  simp [table,control,phase_next]

def check (c : Code) (k d x y : Nat) (r : Bool) :=
  Scale.test (power c) k (quick c k d) (control c k d y) x y r

def add (c : Code) (k d x y : Nat) (i : Fin (rate (power c) (quick c k d))) :=
  credit (power c) k (quick c k d) (control c k d y) x y i

variable {c : Code} {m n k d x y : Nat} {z : Row} {s : Config (Label c)} {r : Bool}

theorem taken (s f fresh half : Bool) (q : Controller c) (x y : Nat) :
    step (program c) (orient s (.test s f fresh half q) (x+1) y)=
      orient s (hit (power c) s f fresh half q) x y := by
  cases s <;> simp [step,program,orient]

theorem empty (s f fresh half : Bool) (q : Controller c) (y : Nat) :
    step (program c) (orient s (.test s f fresh half q) 0 y)=
      orient s (miss c s fresh half q) 0 y := by
  cases s <;> rfl

theorem received (s f : Bool) (q : Controller c) (i : Fin (rate (power c) f)) (x y : Nat) :
    step (program c) (orient s (.inc s f q i) x y)=
      orient s (pay (power c) (table c) s f q i) x (y+1) := by
  cases s <;> rfl

inductive Rel (c : Code) : Config (Label c) → Row → Prop where
  | test {m n k d x y r z} (a : At c m n k d x (used y r) z) :
      Rel c (check c k d x y r) (run z (time c m k d (used y r)))
  | inc {m n k d x y z} {i : Fin (rate (power c) (quick c k d))}
      (a : At c m n k d (x+1) (2*y+1) z) :
      Rel c (add c k d x y i) (run z (time c m k d (2*y+1)+1+i.val))
  | reject {x y z} (a : ¬Halve.alarm.eventually z) : Rel c ⟨.reject,x,y⟩ z
  | stop {x y z} (a : Halve.alarm.fires z) : Rel c ⟨.stop,x,y⟩ z

def Next (c : Code) (s : Config (Label c)) (z : Row) :=
  ∃ t : Nat, 0<t ∧ Rel c (step (program c) s) (run z t) ∧
    ∀ j<t, ¬Halve.alarm.fires (run z j)

theorem live (h : Rel c s z) :
    match program c s.pc with
    | .decX _ _ => Stripes.positive z=decide (0<s.x)
    | .decY _ _ => Stripes.positive z=decide (0<s.y)
    | _ => True := by
  cases h with
  | @test m n k d x y r z a =>
    cases e : side k <;> simp only [check,Scale.test,orient,e,program,if_true,
      Bool.false_eq_true,if_false] <;> exact a.test
  | @inc m n k d x y z i a =>
    cases e : side k <;> simp [add,credit,orient,e,program,Scale.program]
  | _ => trivial

theorem debit (a : At c m n k d (x+1) (used y r) z) :
    Next c (check c k d (x+1) y r) (run z (time c m k d (used y r))) := by
  rw [Next,check,Scale.test,taken]
  have l := a.space (quick c k d)
  have g := rate_pos (power c) (quick c k d)
  cases r with
  | false =>
    refine ⟨unitTime c m k d,by omega,?_,a.moving⟩
    rw [← run_add,← distance]
    exact .test (r:=true) a.debit
  | true =>
    refine ⟨1,by decide,?_,fun t b => a.moving t (by omega)⟩
    rw [← run_add]
    exact .inc (i:=⟨0,rate_pos _ _⟩) a

theorem earn (a : At c m n k d (x+1) (2*y+1) z) (i : Fin (rate (power c) (quick c k d))) :
    Next c (add c k d x y i) (run z (time c m k d (2*y+1)+1+i.val)) := by
  rw [Next,add,credit,received,pay]
  have g := a.space (quick c k d)
  have l := i.isLt
  split
  · rename_i h
    refine ⟨1,by decide,?_,?_⟩
    · rw [← run_add,Nat.add_assoc (time _ _ _ _ _ + 1) i.val 1,
        Nat.add_assoc (rate _ _*y) i.val 1]
      exact .inc (i:=⟨i.val+1,h⟩) a
    intro j b
    rw [Nat.add_assoc (time _ _ _ _ _) 1 i.val,run_add z (time _ _ _ _ _),
      ← run_add (run z (time _ _ _ _ _))]
    exact a.moving (1+i.val+j) (by omega)
  have e : i.val+1=rate (power c) (quick c k d) := by omega
  refine ⟨unitTime c m k d-(1+i.val),by omega,?_,?_⟩
  · rw [← run_add,Nat.add_assoc (time _ _ _ _ _) 1 i.val,Nat.add_assoc (time _ _ _ _ _) (1+i.val) _,
      Nat.add_sub_of_le (by omega),← distance,Nat.add_assoc (rate _ _*y) i.val 1,e,
      ← Nat.mul_succ,turn c k d y]
    have b := a.debit
    rw [show 2*y+1+1=used (y+1) false by simp [used,Nat.mul_add,Nat.add_assoc]] at b ⊢
    exact .test b
  intro j b
  rw [Nat.add_assoc (time _ _ _ _ _) 1 i.val,run_add z (time _ _ _ _ _),
    ← run_add (run z (time _ _ _ _ _))]
  exact a.moving (1+i.val+j) (by omega)

private theorem rejected (h : ¬Halve.alarm.eventually z) (t : Nat)
    (v : Config (Label c)) (e : v.pc=.reject) :
    ∃ d : Nat, 0<d ∧ Rel c v (run (run z t) d) ∧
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

theorem At.exit (b : At c m n k d 0 (2*y+1) z) :
    Rel c (step (program c) (check c k d 0 y true))
      (run z (time c m k d (2*y+1)+59)) := by
  rw [check,Scale.test,Modular.empty]
  simp only [miss,if_true,control]
  split
  · rename_i h
    exact .stop ((b.odd.2 _).mpr ⟨h,rfl⟩)
  rename_i h
  refine .reject ?_
  rintro ⟨t,g⟩
  rw [← run_add] at g
  exact h ((b.odd.2 _).mp g).1

theorem next_check (h : key c (k+1) x=c.reload (key c k d) (phase c (y+1))) :
    step (program c) (check c k d 0 (y+1) false)=
      check c (k+1) x (rate (power c) (quick c k d)*(y+1)) 0 false := by
  rw [check,check,Scale.test,Scale.test,empty]
  simp [control,quick,h,miss,changeSide,swap_side]

theorem zero (b : At c m n k d 0 (used y r) z) :
    Next c (check c k d 0 y r) (run z (time c m k d (used y r))) := by
  cases r with
  | true =>
    have g : At c m n k d 0 (2*y+1) z := b
    refine ⟨59,by decide,?_,?_⟩
    · rw [← run_add];exact g.exit
    intro j l
    rw [← run_add]
    exact b.early _ (by rw [← b.closed];exact Nat.add_lt_add_left l _)
  | false =>
    cases y with
    | zero =>
      rw [Next,check,test,empty]
      exact rejected b.empty _ _ rfl
    | succ y =>
      have g : At c m n k d 0 (2*(y+1)) z := b
      obtain ⟨x,h,q⟩ := g.next
      let t := time c m k d (2*(y+1))
      let u := time c m (k+1) x 0
      have e : u=Halve.tick (cap (power c) m) (k+1) 0 := by
        simp only [u,time,scan,Nat.mul_zero]
      have w : t<u := by
        unfold t;rw [g.closed,e]
        have := b.board.window k;omega
      refine ⟨u-t,by omega,?_,?_⟩
      · rw [← run_add,next_check q,show time c m k d (used (y+1) false)=t by rfl,
          show t+(u-t)=u by omega]
        exact .test h
      intro j l
      change ¬Halve.alarm.fires (run (run z t) j)
      rw [← run_add]
      apply h.early
      have v : u≤endTick (power c) m n (k+1) := by
        rw [e];unfold endTick Halve.tick Halve.point;omega
      omega

theorem instruction (h : Rel c s z) (l : ¬stopped (program c) s) : Next c s z := by
  cases h with
  | @test m n k d x y r z a =>
    cases x with
    | zero => exact zero a
    | succ x => exact debit a
  | inc a => exact earn a _
  | reject a => exact rejected a 0 _ rfl
  | stop => exact False.elim (l rfl)

theorem finished (h : Rel c s z) (l : stopped (program c) s) :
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

def simulation (c : Code) : Realizes (program c) Halve.alarm where
  Rel := Rel c
  advance := instruction
  finish h l := ⟨0,finished h l⟩

end Rule30.Two.Scale.Modular
