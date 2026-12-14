import Rule30.RecurrentAlign

/-!
A packet with two independently writable sites. They travel on the
same two right-moving rays through two visits. In the first visit a
single gate chooses which site to invert. In the second, a fresh
control chooses again. The lower result becomes a new gate command.
-/
namespace Rule30.Recurrent.Dual
open Rule30.Packet Plan.Packed Routing Routing.Op Stride Line

/-- Two consecutive 19-cell commands. -/
structure Words where
  q : Nat
  c : Nat
  r : Nat
  d : Nat

def Words.head (w : Words) := Op.mk 13 19 w.q w.c
def Words.follow (w : Words) := Op.mk 13 19 w.r w.d

def Words.Valid (w : Words) : Prop := w.head.Safe ∧ w.follow.Safe

def Words.load (w : Words) (y : Row) := w.head.load (w.follow.load (Line.clock 46 y))

def Words.Ready (w : Words) (x y : Row) (g : Bool) := At x (w.load y) (signal g)

def mark (x : Row) (z : Int) (e : Bool) : Row := if e then toggle x z else x

def position (x : Row) (e : Bool) := Recurrent.turn (Recurrent.first (Far.emit x e))

def seen (x : Row) (e : Bool) := run (Far.emit x e) 54

/-- Optional single-site diagnostics on the two first writes. -/
def changedPair (x : Row) (e h k : Bool) := mark (mark (seen x e) 49 h) 53 k

/-- An optional diagnostic on the low result of the second visit. -/
def passed (x : Row) (e h k f : Bool) := mark (step (changedPair x e h k)) 50 f

def moved (z : Row) : Row := fun i => run z 6 (i-30)

def settled (z : Row) : Row := fun i => run z 565 (i-288)

def complete (x : Row) (e h k f : Bool) := settled (passed x e h k f)

theorem ordinary (x : Row) : complete x false false false false = frame x 48 := by
  funext i
  change run (run (run (run x 4) 54) 1) 565 (i-288) = _
  rw [← run_add,← run_add,← run_add,frame]
  rfl

theorem unmarked (x : Row) : seen x false = run x 58 := by
  change run (run x 4) 54 = _
  rw [← run_add]

theorem after_step (x : Row) : passed x false false false false = run x 59 := by
  change step (seen x false) = _
  rw [unmarked];rfl

theorem at58 (x : Row) (e : Bool) (j : Int) :
    run (position x e) 32 j = seen x e (j-12) := by
  unfold position Recurrent.turn Recurrent.first seen
  rw [translate,← run_add,translate,← run_add]
  congr 1
  omega

theorem at65 (x : Row) (e : Bool) (j : Int) :
    frame (position x e) 3 j = run (seen x e) 7 (j-30) := by
  unfold frame position Recurrent.turn Recurrent.first seen
  rw [translate,← run_add,translate,← run_add,← run_add]
  congr 1
  omega

theorem safe_marks (x : Row) (e h k f : Bool) (j : Int) (lo : j < 0) :
    moved (passed x e h k f) j = frame (position x e) 3 j := by
  rw [at65,moved,show (7:Nat)=1+6 by rfl,run_add]
  apply light_cone
  intro i _ hi
  change mark (step (changedPair x e h k)) 50 f i = run (seen x e) 1 i
  have before (s : Int) (early : s < 49) : changedPair x e h k s = seen x e s := by
    cases h <;> cases k <;> simp [changedPair,mark,toggle,show s ≠ 49 by omega,
      show s ≠ 53 by omega]
  cases f <;> simp [mark,toggle,show i ≠ 50 by omega,run,step,before i (by omega),
    before (i-1) (by omega),before (i+1) (by omega)]

theorem settled_eq (z : Row) : settled z = frame (moved z) 43 := by
  funext i
  unfold settled frame moved
  rw [translate,← run_add]
  congr 1
  omega

variable {w : Words} {x y : Row} {g : Bool}

theorem Words.tail (v : w.Valid) {n : Nat} (h : Tail y n) : Tail (w.load y) (n+48) :=
  op_tail (op_tail (clock_tail h 46) v.2) v.1

theorem Words.present (v : w.Valid) (r : w.Ready x y g) : Has x (-19) 19 w.q :=
  (readied v.1 r.base).1

theorem Words.early (v : w.Valid) (r : w.Ready x y g) (e : Bool) :
    LeftEq (Recurrent.first (Far.emit x e)) (w.follow.load (Line.clock 46 y)) := by
  intro i hi
  have same := (readied v.1 r.base).2 i hi
  change run x 13 (i+13-19) = _ at same
  rw [← same,show i+13-19=i-6 by omega,show (13:Nat)=4+9 by decide,run_add,Recurrent.first]
  apply light_cone
  intro j _ hj
  cases e
  · rfl
  · exact if_neg (show j ≠ 72 by omega)

theorem Words.second (v : w.Valid) (r : w.Ready x y g) (e : Bool) :
    Has (Recurrent.first (Far.emit x e)) (-19) 19 w.r ∧
    LeftEq (position x e) (Line.clock 46 y) := by
  obtain ⟨p,u⟩ := readied v.2 (Words.early v r e)
  refine ⟨p,?_⟩
  intro i hi
  have h := u i hi
  change run _ 13 (i+13-19) = _ at h
  rwa [position,Recurrent.turn,show i-6=i+13-19 by omega]

theorem Words.beyond (v : w.Valid) (r : w.Ready x y g) (e h k f : Bool) :
    LeftEq (complete x e h k f) y := by
  have pass := (Words.second v r e).2
  rw [show (46:Nat)=3+43 by decide,clock_add] at pass
  rw [complete,settled_eq]
  apply clock_read
  intro i hi
  rw [safe_marks _ _ _ _ _ _ hi]
  exact clock_read pass i hi

theorem Words.known (v : w.Valid) (r : w.Ready x y g) (e : Bool) :
    Has (position x e) (-874) 874 (prior 46) := by
  have a := (Words.second v r e).2
  have b := before (x:=ground) (fun _ _ => rfl) 46 (by decide)
  intro i hi
  rw [a _ (by omega),command_word 46 y _ (by omega) (by omega),b _ hi]
  rfl

end Rule30.Recurrent.Dual
