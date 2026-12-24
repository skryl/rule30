import Rule30.TwoMachine

/-!
How much work can two synchronously steered sensors do?
The test medium has a single marker in uniform translation.
This file defines its sensor geometry. It makes no assertion about
the values in a Rule 30 orbit.
-/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

inductive Rate where
  | boot | raiseX | raiseY | keep | lowerX | lowerY
  deriving DecidableEq, Repr

/-- One transfer removes this many units from the primary gap. -/
def Rate.take : Rate → Nat
  | .boot => 1
  | .lowerX => 4
  | .lowerY => 6
  | _ => 2

def Rate.give : Rate → Nat
  | .boot => 4
  | .raiseX => 14
  | .raiseY => 21
  | _ => 7

theorem Rate.positive (d : Rate) : 0 < d.take ∧ 0 < d.give ∧ d.take < d.give := by
  cases d <;> decide

inductive Motion where
  | send (d : Rate)
  | receive
  deriving DecidableEq, Repr

/-- Coordinates in blocks. A block of time is 370290 ticks.
The two ray indices are in blocks of 543348 cells. -/
structure Cursor where
  k : Nat
  r : Nat
  f : Nat
  deriving DecidableEq, Repr

def Cursor.add (p q : Cursor) : Cursor :=
  ⟨p.k+q.k,p.r+q.r,p.f+q.f⟩

def Motion.shift : Motion → Cursor
  | .send d =>
    let u := 24686*(d.give-d.take)
    ⟨u+d.take,u,u+d.give+d.take⟩
  | .receive => ⟨24684,24686,24683⟩

def Aligned (p : Cursor) : Prop := 24686*p.f + 24685*p.r = 2*(24686*p.k)

instance (p : Cursor) : Decidable (Aligned p) := by unfold Aligned; infer_instance

/-- The same slope interval and folded second ray as on the
zero-offset sublattice of the two-arm reader. Both sites move
strictly west, strictly slower than one cell per tick. -/
def Allowed (p : Cursor) : Prop :=
  Aligned p ∧ 4 ≤ p.r ∧ p.r ≤ 500000 ∧
  24684*p.r ≤ 24686*p.k ∧ 24686*p.k ≤ 24696*p.r ∧
  370290*p.k < 543348*p.r ∧ 543348*p.r < 2*(370290*p.k) ∧
  370290*p.k < 543348*p.f ∧ 543348*p.f < 2*(370290*p.k) ∧
  370290*p.k ≤ 200000000000

instance (p : Cursor) : Decidable (Allowed p) := by unfold Allowed; infer_instance

theorem allowed (m : Motion) : Allowed m.shift := by
  cases m with
  | receive => decide +kernel
  | send d => cases d <;> decide +kernel

theorem aligned {p : Cursor} (h : Aligned p) (m : Motion) :
    Aligned (p.add m.shift) := by
  have a := (allowed m).1
  simp only [Aligned,Cursor.add] at *
  omega

theorem image {p : Cursor} (h : Aligned p) :
    (2*(24686*p.k)+24685-24685*p.r)/24686=p.f := by
  unfold Aligned at h
  omega

def Cursor.tick (p : Cursor) := 370290*p.k
def site (t r : Nat) : Int := (t : Int)-543348*r

/-- A straight trajectory with a fixed, input-independent speed.
Only the starting location of the marker varies. -/
def marker (n t : Nat) : Int := 543348*(n : Int)-↑(173058*t/370290)
def field (n t : Nat) (i : Int) : Bool := decide (i=marker n t)

theorem drift (n t : Nat) :
    marker n (t+1)=marker n t ∨ marker n (t+1)=marker n t-1 := by
  unfold marker
  omega

theorem line (n k : Nat) :
    marker n (370290*k) = 543348*(n : Int)-173058*k := by
  rw [marker, ← Nat.mul_assoc, Nat.mul_comm 173058, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0 < 370290)]
  simp

def gap (n k r : Nat) : Int := (n : Int)+r-k

theorem observed (n k r : Nat) :
    field n (370290*k) (site (370290*k) r) = decide (gap n k r=0) := by
  simp only [field,line,site,gap]
  congr 1
  apply propext
  omega

theorem advance (n : Nat) (p : Cursor) (m : Motion) :
    let q := p.add m.shift
    match m with
    | .send d => gap n q.k q.r = gap n p.k p.r - d.take ∧
                 gap n q.k q.f = gap n p.k p.f + d.give
    | .receive => gap n q.k q.r = gap n p.k p.r + 2 ∧
                  gap n q.k q.f = gap n p.k p.f - 1 := by
  cases m <;> simp only [gap, Cursor.add, Motion.shift] <;> omega

end Rule30.Two.ProbeWall
