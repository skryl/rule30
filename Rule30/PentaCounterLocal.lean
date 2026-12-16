import Rule30.PentaCounterInverse

/-! Local growth, copying and erasure on the whole counter format. -/
namespace Rule30.Penta.Counter
set_option Elab.async false
open Symbol Rule
variable {Q : Type} {p : Program Q} {i j : Q} {r q w : Bool} {f g : Label Q}

def Copies (p : Program Q) (w q : Bool) (f g : Label Q) :=
  ∀ c, Scan (controller p) w q [f c] q [g c]

theorem Copies.sequence (h : Copies p w q f g) (b : Bool) (x : List Letter) :
    Scan (controller p) w q (run f b x) q (run g b x) := by
  induction x with
  | nil => exact .nil _
  | cons d x ih => exact (h (.value b d)).append ih

theorem Copies.all (h : Copies p w q f g) (n : Nat) :
    Scan (controller p) w q (block f n) q (block g n) :=
  ((h.sequence false _).append (((h .left).append (h .mid)).append (h .right))).append
    (h.sequence true _)

theorem keepBlock (h : ∀ c, rule p (f c) = keep (g c) w) (q : Bool) (n : Nat) :
    Scan (controller p) w q (block f n) q (block g n) := by
  apply Copies.all
  intro c
  exact freeScan (h c) q

def Growing (p : Program Q) (i j : Q) (r : Bool) :=
  ∀ c, rule p (current i r c) = increase j r c

theorem Growing.expandRun (h : Growing p i j r) (b : Bool) (x : List Letter) :
    Scan (controller p) false false (run (current i r) b x) false
      (run (current j r) b (x.flatMap (expand b))) := by
  induction x with
  | nil => exact .nil _
  | cons d x ih =>
    rw [List.flatMap_cons,run.append]
    have a : Scan (controller p) false false [current i r (.value b d)] false
        (run (current j r) b (expand b d)) := freeScan (h (.value b d)) false
    exact a.append ih

theorem Growing.block (h : Growing p i j r) (n : Nat) :
    Scan (controller p) false false (block (current i r) n) false
      (block (current j r) (n+1)) := by
  have m : Scan (controller p) false false (middle (current i r)) false
      (middle (current j r)) :=
    ((freeScan (h .left) false).append (freeScan (h .mid) false)).append (freeScan (h .right) false)
  exact ((h.expandRun false (numeral false n)).append m).append (h.expandRun true (numeral true n))

theorem erase (h : p i = .halt) (r : Bool) (n : Nat) :
    Scan (controller p) false false (block (current i r) n) false [] := by
  have a (c : Cell) : Scan (controller p) false false [current i r c] false [] :=
    freeScan (g:=fun _ => []) (by rw [rule,h]; rfl) false
  have b (t : Bool) (x : List Letter) :
      Scan (controller p) false false (run (current i r) t x) false [] := by
    induction x with
    | nil => exact .nil _
    | cons d x ih => exact (a (.value t d)).append ih
  exact ((b false _).append (((a .left).append (a .mid)).append (a .right))).append (b true _)

theorem localCycle {u v : Tape Q} (h : Scan (controller p) false false u false v) :
    Cycle (controller p) u v := by
  simpa using Cycle.plain (.nil false) h

theorem incX (h : p i = .incX j) (m n : Nat) :
    Cycle (controller p) (input ⟨i,m,n⟩) (input ⟨j,m+1,n⟩) := by
  have x : Growing p i j false := fun _ => by rw [rule,h]; rfl
  have y : ∀c, rule p (current i true c) = keep (current j true c) false :=
    fun _ => by rw [rule,h]; rfl
  exact localCycle ((x.block m).append (keepBlock y false n))

theorem incY (h : p i = .incY j) (m n : Nat) :
    Cycle (controller p) (input ⟨i,m,n⟩) (input ⟨j,m,n+1⟩) := by
  have x : ∀c, rule p (current i false c) = keep (current j false c) false :=
    fun _ => by rw [rule,h]; rfl
  have y : Growing p i j true := fun _ => by rw [rule,h]; rfl
  exact localCycle ((keepBlock x false m).append (y.block n))

theorem stopped (h : p i = .halt) (m n : Nat) :
    Cycle (controller p) (input ⟨i,m,n⟩) [] :=
  localCycle ((erase h false m).append (erase h true n))

end Rule30.Penta.Counter
