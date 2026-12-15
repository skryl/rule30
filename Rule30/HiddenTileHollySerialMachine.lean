import Rule30.HiddenTileHollySerialEnd

/-! Uniform simulation of every eight-state binary DFA. Only the
two letter maps, a final test and a constant start are used to
construct rows. The register contains every prefix state. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

structure Machine where
  init : Value
  update : Bool → Map
  accept : Value → Bool

variable (d : Machine) (w : Input)

def Machine.read (w : Input) := w.foldl (fun i b => d.update b i) d.init
def Machine.accepts (w : Input) := d.accept (d.read w)
def Machine.test : Map := fun i => if d.accept i then 4 else 0
def Machine.commands (w : Input) := w.map d.update ++ [d.test]
def Machine.encoding := encode d.commands (fun _ => d.init)
def Machine.board (w : Input) := d.encoding.row w

theorem Machine.valid : Loaded (d.board w) (d.commands w) d.init :=
  loaded d.commands (fun _ => d.init) w

theorem Machine.length : (d.commands w).length=w.length+1 := by
  simp [commands]

theorem Machine.size : (d.encoding.data w).length≤720095+709278*w.length := by
  have q := Serial.size d.commands (fun _ => d.init) w
  rw [d.length] at q
  unfold encoding
  omega

theorem Machine.fold (i : Value) :
    eval (w.map d.update) i=w.foldl (fun s b => d.update b s) i := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,eval,List.foldl_cons,ih]

theorem Machine.ending :
    eval (d.commands w) d.init=d.test (d.read w) := by
  suffices ∀i,eval (d.commands w) i=d.test (w.foldl (fun s b => d.update b s) i) from
    this d.init
  intro i
  unfold commands
  induction w generalizing i with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,List.cons_append,eval,List.foldl_cons,ih]

theorem Machine.acceptance : eval (d.commands w) d.init=4 ↔ d.accepts w=true := by
  rw [d.ending,test,accepts]
  split
  · simp_all
  simp_all

theorem Machine.trace (k : Nat) (a : k≤w.length) :
    value (d.commands w) d.init k=d.read (w.take k) := by
  rw [value,commands,List.take_append_of_le_length (by simpa using a),
    ←List.map_take,d.fold,read]

theorem Machine.register (k : Nat) (a : k≤w.length) :
    let b := (d.read (w.take k)).val
    run (d.board w) (period*k) 4=b.testBit 2 ∧
    run (d.board w) (period*k) 6=b.testBit 1 ∧
    run (d.board w) (period*k) 7=b.testBit 0 := by
  have q := (d.valid w).stored (k:=k) (by rw [d.length];omega)
  rwa [d.trace w k a] at q

theorem Machine.vertical (t : Nat) :
    finalWord (d.board w) t ↔ t=anchor (w.length+1) ∧ d.accepts w=true := by
  rw [(d.valid w).finalVertical,d.length,d.acceptance]

theorem Machine.spatial (t : Nat) :
    finalDetector.fires (run (d.board w) t) ↔ t=anchor (w.length+1) ∧ d.accepts w=true := by
  rw [(d.valid w).finalSpatial,d.length,d.acceptance]

theorem Machine.decides :
    d.encoding.left=west ∧ d.encoding.right=east ∧
    ∀u,(d.encoding.data u).length≤720095+709278*u.length ∧
      (d.accepts u=true ↔ finalDetector.eventually (d.encoding.row u)) ∧
      (∀t,finalWord (d.encoding.row u) t ↔ finalDetector.fires (run (d.encoding.row u) t)) := by
  refine ⟨rfl,rfl,fun u => ⟨d.size u,?_,fun t => (d.vertical u t).trans (d.spatial u t).symm⟩⟩
  constructor
  · intro h
    exact ⟨_,(d.spatial u _).mpr ⟨rfl,h⟩⟩
  rintro ⟨t,h⟩
  exact ((d.spatial u t).mp h).2

end Rule30.HiddenTile.Holly.Home.Serial
