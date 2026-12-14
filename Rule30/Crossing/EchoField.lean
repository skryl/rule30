import Rule30.Crossing.EchoSweep

/-!
Repeating any nonempty table word forever. The compiler for one table
consumes 120 rays. Successive finite approximations therefore define
a unique left half-line. A translated physical return proves that this
half-line is eventually periodic.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def program : List Table → Row → Row
  | [], y => y
  | p::ps,y => load p (program ps y)

def Acting (x : Row) (s : Pair) (ps : List Table) (y : Row) :=
  Same x (program ps y) 0 ∧ State x s

variable {x y z : Row} {s : Pair} {p : Table} {ps : List Table} {m n : Nat}

theorem Acting.step (h : Acting x s (p::ps) y) :
    Acting (advance x) (Path.step s p) ps y := by
  have e := moves (p:=p) (y:=program ps y) h.1 h.2
  exact ⟨e.2.2,e.2.1⟩

theorem Acting.select (h : Acting x s (p::ps) y) (v : Bool) :
    Acting (Path.select x s p v) (choose p v) ps y := by
  have e := forced (p:=p) (y:=program ps y) h.1 h.2 v
  exact ⟨e.2,e.1⟩

theorem Acting.through (h : Acting x s ps y) :
    Same (stage x ps.length) y 0 ∧ State (stage x ps.length) (execute s ps) := by
  induction ps generalizing x s with
  | nil => rw [List.length_nil,stage_zero];exact h
  | cons p ps ih =>
    rw [List.length_cons,show ps.length+1=1+ps.length by omega,stage_add,stage_one]
    exact ih h.step

private theorem keep (o : Op) (y : Row) (le : n ≤ m) :
    Op.Pins (o.fill y m) (o.width+n) (o.fill y n) := by
  intro i lo hi
  induction m with
  | zero => obtain rfl : n=0 := by omega
            rfl
  | succ m ih =>
    by_cases eq : m+1=n
    · rw [eq]
    rw [Op.fill]
    dsimp only
    rw [if_neg (by omega)]
    exact ih (by omega)

private theorem loaded (o : Op) (y : Row) (n : Nat) :
    Op.Pins (o.load y) (o.width+n) (o.fill y n) := by
  intro i lo hi
  by_cases e : n ≤ (-i).toNat
  · exact keep o y e _ lo hi
  exact (keep o y (m:=n) (n:=(-i).toNat) (by omega) i (by omega) hi).symm

private theorem fill_eq (o : Op) (h : Op.Pins x n y) :
    o.fill x n = o.fill y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i lo hi => h _ (by omega) hi)
    funext i
    rw [Op.fill,Op.fill]
    simp only [e,h _ (show -(↑(n+1):Int) ≤ -(n:Int)-1 by omega) (by omega)]

private theorem pin (o : Op) (h : Op.Pins x n y) :
    Op.Pins (o.load x) (o.width+n) (o.load y) := by
  intro i lo hi
  rw [loaded o x n i lo hi,loaded o y n i lo hi,fill_eq o h]

theorem pin_load (p : Table) (h : Op.Pins x n y) :
    Op.Pins (load p x) (120+n) (load p y) := by
  have e := pin extract (pin (first p) (pin (middle p) (pin terminal (pin terminal h))))
  rw [show 120+n=extract.width+((first p).width+((middle p).width+
    (terminal.width+(terminal.width+n)))) by
      change 120+n=26+(24+(22+(24+(24+n))));omega]
  exact e

theorem pin_program (ps : List Table) (h : Op.Pins x n y) :
    Op.Pins (program ps x) (120*ps.length+n) (program ps y) := by
  induction ps with
  | nil => simpa [program]
  | cons p ps ih =>
    rw [List.length_cons,Nat.mul_succ,show 120*ps.length+120+n=120+(120*ps.length+n) by omega]
    exact pin_load p ih

def paper (ps : List Table) : Nat → Row
  | 0 => fun _ => false
  | n+1 => program ps (paper ps n)

private theorem nested (pos : 0 < ps.length) (le : n ≤ m) :
    Op.Pins (paper ps m) n (paper ps n) := by
  induction n generalizing m with
  | zero => intro i lo hi;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro i lo hi
      exact pin_program ps (ih (m:=m) (by omega)) _ (by omega) hi

def field (ps : List Table) : Row := fun i => paper ps (-i).toNat i

private theorem page (pos : 0 < ps.length) (n : Nat) :
    Op.Pins (field ps) n (paper ps n) := by
  intro i lo hi
  by_cases h : n ≤ (-i).toNat
  · exact nested pos h _ lo hi
  exact (nested pos (n:=(-i).toNat) (m:=n) (by omega) i (by omega) hi).symm

theorem fixed_point (pos : 0 < ps.length) : Same (field ps) (program ps (field ps)) 0 := by
  intro i hi
  rw [page pos ((-i).toNat+1) i (by omega) hi,paper]
  exact (pin_program ps (page pos (-i).toNat) i (by omega) hi).symm

theorem consumes (h : Same x (program ps y) 0) :
    Same (stage x ps.length) y 0 := by
  induction ps generalizing x with
  | nil => rw [List.length_nil,stage_zero];exact h
  | cons p ps ih =>
    rw [List.length_cons,show ps.length+1=1+ps.length by omega,stage_add,stage_one]
    exact ih (restored (p:=p) (y:=program ps y) h)

theorem returns (pos : 0 < ps.length) :
    Tail.Return (field ps) 0 (75*ps.length) (120*ps.length) := by
  intro i hi
  have e := consumes (fixed_point pos) i hi
  rw [stage,atSite,show -120*↑ps.length+i=i-↑(120*ps.length) by omega] at e
  simpa [front,run] using e

theorem periodic (pos : 0 < ps.length) :
    ∃ start period : Nat, 120*ps.length ≤ start ∧ 0 < period ∧
      start+period ≤ 120*ps.length+2^(Tail.size 0 (75*ps.length) (120*ps.length)) ∧
      ∀ i : Int, i ≤ -(start:Int) → field ps (i-period) = field ps i := by
  obtain ⟨a,b,lt,le,eq⟩ := Tail.periodic (returns pos) (by omega)
  refine ⟨120*ps.length+a,b-a,by omega,by omega,by omega,fun i lo => ?_⟩
  have e := eq (-(↑(120*ps.length):Int)-a-i).toNat
  rw [show -(↑(120*ps.length):Int)-a-↑(-(↑(120*ps.length):Int)-a-i).toNat=i by omega,
    show -(↑(120*ps.length):Int)-b-↑(-(↑(120*ps.length):Int)-a-i).toNat=i-↑(b-a) by omega] at e
  exact e.symm

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
