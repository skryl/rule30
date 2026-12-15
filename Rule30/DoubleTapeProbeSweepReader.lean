import Rule30.DoubleTapeProbeSweepTrace

/-! An observer state consisting solely of a label and two widths.
The response accepts an arbitrary one-bit stream. Its finite
prefix determines both the new observer state and the duration.
The absolute date in the runner only indexes the ambient orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

structure Watch (Q : Type) where
  pc : Q
  k : Nat
  l : Nat

variable {Q : Type} {u : Watch Q} {i : Two.Instr Q} {f g : Nat → Bool}

def showWatch (v : Control Q) := Watch.mk v.pc v.data.k v.data.l
def gauge (u : Watch Q) := Store.mk (init true) u.k u.l
def width (u : Watch Q) := u.k+u.l+1
def needed (u : Watch Q) := span (width u)*radix (width u)
def pause (u : Watch Q) (i : Two.Instr Q) := lead (gauge u) i

def respond (u : Watch Q) (i : Two.Instr Q) (f : Nat → Bool) : Watch Q × Nat :=
  let q := (collect f (width u) (radix (width u))).getD 0
  let r := route u.pc (gauge u) q i
  (⟨r.pc,r.k,r.l⟩,r.delay+overhead (gauge u))

theorem respond.prefix (i : Two.Instr Q) (e : ∀ t<needed u, f t=g t) :
    respond u i f=respond u i g := by
  rw [respond,respond,collect.prefix (w:=width u) (i:=radix (width u)) e]

theorem respond.room (u : Watch Q) (i : Two.Instr Q) (f : Nat → Bool) :
    pause u i+needed u≤(respond u i f).2 := by
  let q := (collect f (width u) (radix (width u))).getD 0
  let s := gauge u
  have a := (route.lower u.pc s q i).1
  change lead s i+span (size s+1)*radix (size s+1)≤(route u.pc s q i).delay+overhead s
  rw [span,Nat.add_mul,Nat.one_mul,Nat.mul_comm (block _),←overhead]
  rw [radix.double,←show capacity s=radix (size s) from rfl]
  omega

theorem respond.same (v : Control Q) (p : Q → Two.Instr Q) :
    let i := p v.pc
    let h := showWatch v
    respond h i (line (advance v.data.mem (pause h i)) (width h))=
      (showWatch (act p v),duration v.pc v.data i) := by
  dsimp only [respond]
  rw [collect.read]
  rfl

def runReader (p : Q → Two.Instr Q) (c : Two.Config Q) : Nat → Watch Q × Nat
  | 0 => (showWatch (encode c),Pass.beginAt c)
  | n+1 =>
    let (h,t) := runReader p c n
    let i := p h.pc
    let r := respond h i (dateBit (t+pause h i) (width h))
    (r.1,t+r.2)

theorem runReader.correct (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    runReader p c n=(showWatch (execute p c n),date p c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let v := execute p c n
    let h := showWatch v
    let i := p v.pc
    have t := respond.same v p
    dsimp only at t
    rw [show v.data.mem=Mirror.start (date p c n) from (invariant p c n).2,
      Mirror.start,←advance.add,←Mirror.start,line.run] at t
    rw [runReader,ih]
    change ((respond h i (dateBit (date p c n+pause h i) (width h))).1,
      date p c n+(respond h i (dateBit (date p c n+pause h i) (width h))).2)=_
    rw [show respond h i _=_ from t]
    rw [show execute p c (n+1)=act p v from successor ..]
    rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
