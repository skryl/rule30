import Rule30.Crossing.EchoControl

/-!
Repeating a fixed nonempty command word on one infinite orbit.
The left half-line is determined by successively longer prefixes,
and a physical return makes its tail periodic.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

variable {x y : Row} {ps : List Instr} {m n : Nat}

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

private theorem pin_train (ps : List Op) (h : Op.Pins x n y) :
    Op.Pins (Train.load ps x) (Train.width ps+n) (Train.load ps y) := by
  induction ps with
  | nil => simpa [Train.load,Train.width]
  | cons p ps ih =>
    rw [Train.load,Train.load,Train.width,Nat.add_assoc]
    exact pin p ih

theorem pin_load (g : Instr) (h : Op.Pins x n y) :
    Op.Pins (load g x) (240+n) (load g y) := by
  have e := pin (start g) (pin_train (program g) h)
  rw [show 240+n=(start g).width+(Train.width (program g)+n) by
    rw [show Train.width (program g)=216 by cases g <;> rfl]
    change 240+n=24+(216+n);omega]
  exact e

theorem pin_chain (ps : List Instr) (h : Op.Pins x n y) :
    Op.Pins (chain ps x) (240*ps.length+n) (chain ps y) := by
  induction ps with
  | nil => simpa [chain]
  | cons p ps ih =>
    rw [List.length_cons,Nat.mul_succ,show 240*ps.length+240+n=240+(240*ps.length+n) by omega]
    exact pin_load p ih

def paper (ps : List Instr) : Nat → Row
  | 0 => fun _ => false
  | n+1 => chain ps (paper ps n)

private theorem nested (pos : 0 < ps.length) (le : n ≤ m) :
    Op.Pins (paper ps m) n (paper ps n) := by
  induction n generalizing m with
  | zero => intro i lo hi;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro i lo hi
      exact pin_chain ps (ih (m:=m) (by omega)) _ (by omega) hi

def field (ps : List Instr) : Row := fun i => paper ps (-i).toNat i

private theorem page (pos : 0 < ps.length) (n : Nat) :
    Op.Pins (field ps) n (paper ps n) := by
  intro i lo hi
  by_cases h : n ≤ (-i).toNat
  · exact nested pos h _ lo hi
  exact (nested pos (n:=(-i).toNat) (m:=n) (by omega) i (by omega) hi).symm

theorem fixed_point (pos : 0 < ps.length) : Same (field ps) (chain ps (field ps)) 0 := by
  intro i hi
  rw [page pos ((-i).toNat+1) i (by omega) hi,paper]
  exact (pin_chain ps (page pos (-i).toNat) i (by omega) hi).symm

theorem returns (pos : 0 < ps.length) :
    Tail.Return (field ps) 0 (150*ps.length) (240*ps.length) := by
  intro i hi
  have e := consumes (fixed_point pos) i hi
  rw [stage,atSite,show -240*↑ps.length+i=i-↑(240*ps.length) by omega] at e
  simpa [front,run] using e

theorem periodic (pos : 0 < ps.length) :
    ∃ start period : Nat, 240*ps.length ≤ start ∧ 0 < period ∧
      start+period ≤ 240*ps.length+2^(Tail.size 0 (150*ps.length) (240*ps.length)) ∧
      ∀ i : Int, i ≤ -(start:Int) → field ps (i-period) = field ps i := by
  obtain ⟨a,b,lt,le,eq⟩ := Tail.periodic (returns pos) (by omega)
  refine ⟨240*ps.length+a,b-a,by omega,by omega,by omega,fun i lo => ?_⟩
  have e := eq (-(↑(240*ps.length):Int)-a-i).toNat
  rw [show -(↑(240*ps.length):Int)-a-↑(-(↑(240*ps.length):Int)-a-i).toNat=i by omega,
    show -(↑(240*ps.length):Int)-b-↑(-(↑(240*ps.length):Int)-a-i).toNat=i-↑(b-a) by omega] at e
  exact e.symm

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
