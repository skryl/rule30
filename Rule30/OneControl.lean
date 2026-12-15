import Rule30.OneArrival

/-! A fixed controller for a marked program. The position within an
appendant and the source phase are both finite. No addresses,
previous segments, elapsed times or input lengths are stored. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Plan (Target)
open Queue (body)
open Pulse (Word)

structure Code (p : Target) where
  q : p.Phase
  r : Slot p

inductive Mode (p : Target) where
  | read (a : Code p) (second : Bool) (phase : Fin 7)
  | grow (a : Code p)
  | wait (a : Code p)
  | dead
  | hit

structure State (p : Target) where
  mode : Mode p
  count : Nat

variable {p : Target}

def Code.prod (a : Code p) := p.prog.rules a.q

def Code.step (a : Code p) (v : Word) : Code p :=
  ⟨p.inc a.q,bump p a.r v⟩

def seek (a : Code p) := Mode.read a false 0
def phase (t : Nat) : Fin 7 := ⟨t%7,Nat.mod_lt _ (by decide)⟩
def inc (r : Fin 7) := phase (r.val+1)

theorem inc_phase (t : Nat) : inc (phase t)=phase (t+1) :=
  Fin.ext (Nat.mod_add_mod ..)

def onOne (a : Code p) : Mode p :=
  if a.q=p.mark then .hit
  else if a.prod=[] then seek (a.step []) else .grow a

def record (a : Code p) (second : Bool) (r : Fin 7) : Mode p :=
  if second then
    if r.val=1 then seek (a.step []) else .dead
  else
    if r.val=1 then onOne a else .read a true 0

def skip : Mode p → Bool
  | .grow _ => true
  | _ => false

/-- The nonzero initial charge of a growth trial comes from the
finite table. In this case the old counter has reached zero. -/
def launched (m : Mode p) (d : Nat) : State p :=
  match m with
  | .grow a => ⟨m,budget p a.r (body a.prod)⟩
  | _ => ⟨m,d⟩

def upon (a : Code p) (second : Bool) (r : Fin 7) : Meter → State p
  | .up k => ⟨.read a second r,k⟩
  | .down k => ⟨record a second r,k +
      match record a second r with
      | .grow c => budget p c.r (body c.prod)
      | _ => 0⟩

def result (a : Code p) : Meter → State p
  | .up k => ⟨.wait (a.step a.prod),k-64⟩
  | .down k => ⟨.grow a,k⟩

def arrive (a : Code p) : Meter → State p
  | .up k => ⟨.wait a,k-32⟩
  | .down k => ⟨seek a,k⟩

def applyOne (f : Bool) (g w : Nat) (s : State p) : State p :=
  match s.mode with
  | .read a b i =>
    if f then
      let r := inc i
      upon a b r (check (skip (record a b r)) s.count g)
    else s
  | .grow a => result a (scale (radix p) s.count (2*body a.prod*w))
  | .wait a => arrive a (check false s.count (if f then g else 0))
  | _ => s

theorem rise (a : Code p) (b : Bool) (i : Fin 7) (d g w : Nat) (h : d<g) :
    applyOne true g w ⟨.read a b i,d⟩=launched (record a b (inc i)) g := by
  simp only [applyOne,if_true,test,if_pos h,upon]
  cases record a b (inc i) <;> simp [skip,launched]

theorem miss (a : Code p) (b : Bool) (i : Fin 7) (d g w : Nat) (h : ¬d<g) :
    applyOne true g w ⟨.read a b i,d⟩=⟨.read a b (inc i),d⟩ := by
  simp [applyOne,test,h,upon]

theorem by_clock (a : Code p) (d : Nat) (f : Bool) (g w : Nat) :
    applyOne f g w ⟨.grow a,d⟩=
      if 2*body a.prod*w≤d then ⟨.wait (a.step a.prod),d-64⟩
      else ⟨.grow a,d*radix p⟩ := by
  simp only [applyOne,stretch (radix p) _ _ (Nat.pow_pos (by decide : 0<8))]
  split <;> rfl

theorem by_gap (a : Code p) (d : Nat) (f : Bool) (g w : Nat) :
    applyOne f g w ⟨.wait a,d⟩=
      if d<(if f then g else 0) then ⟨seek a,(if f then g else 0)⟩
      else ⟨.wait a,d-32⟩ := by
  simp only [applyOne,test]
  generalize (if f then g else 0)=z
  split <;> rfl

end Rule30.One
