import Rule30.TransitLinkSchedule

/-!
A closed transition on the sparse raw tape. On the branch with
current control d, the remaining tape undergoes a unitriangular
permutation. Its leading digit becomes the XOR answer. Both the
map and its inverse are defined on every tape independently of
the launch number, using only finite observations per output digit.
-/
namespace Rule30.Transit.Link
open Arithmetic (Tape Transform Agree Unitriangular)
open Post (convert)

def push (d : Bool) (w : Tape) : Tape
  | 0 => d
  | j+1 => w j

def tail (w : Tape) : Tape := fun j => w (j+1)
def sectionMap (f : Transform) (d : Bool) : Transform := fun w => tail (f (push d w))

theorem rebuild (w : Tape) {d : Bool} (e : w 0=d) : push d (tail w)=w := by
  funext i
  cases i
  · exact e.symm
  rfl

theorem sectionMap.unit {f : Transform} (u : Unitriangular f) (d : Bool) :
    Unitriangular (sectionMap f d) := by
  intro w v j h
  have g : Agree (j+1) (push d w) (push d v) := by
    intro k lo
    cases k
    · rfl
    exact h _ (by omega)
  exact u _ _ _ g

def offset (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) (d : Bool) :=
  period p i * elapsed (bias x p r i) d

def advance (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) (d : Bool) :=
  sectionMap (convert (memory x p r i 0) (memory x p r i (offset x p r i d))) d

def restore (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) (d : Bool) :=
  sectionMap (convert (memory x p r i (offset x p r i d)) (memory x p r i 0)) false

def action (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) : Transform :=
  fun w => advance x p r i (w 0) (tail w)

variable {x : Row} {p i : Nat} {r : Nat → Int}

theorem Level.coordinates (h : Level x p r i) (q : Nat) :
    let d := source x p r i q
    memory x p r i (offset x p r i d) q =
      push false (memory x p r (i+1) 0 (route (bias x p r i) q)) := by
  dsimp only
  have e : time p i q+offset x p r i (source x p r i q)=
      time p (i+1) (route (bias x p r i) q) := by
    rw [time.raise,time,time,route.duration,← h.phase,Nat.mul_add,offset]
  funext j
  rw [memory.raw,e]
  cases j with
  | zero =>
    rw [time.raise]
    exact h.off _
  | succ j =>
    rw [push,memory.raw,Nat.add_zero,show i+(j+1)=i+1+j by omega];rfl

theorem Level.forward (h : Level x p r i) (d : Bool) :
    Unitriangular (advance x p r i d) :=
  sectionMap.unit (h.convert _ _).1 _

theorem Level.backward (h : Level x p r i) (d : Bool) :
    Unitriangular (restore x p r i d) :=
  sectionMap.unit (h.convert _ _).1 _

theorem Level.simulates (h : Level x p r i) (q : Nat) :
    action x p r i (memory x p r i 0 q)=
      memory x p r (i+1) 0 (route (bias x p r i) q) := by
  rw [action,advance,sectionMap,rebuild _ rfl,memory.zero,(h.convert 0 _).2.1,h.coordinates]
  rfl

private theorem low {f : Transform} (u : Unitriangular f) (w v : Tape) (e : w 0=v 0) :
    f w 0=f v 0 :=
  u.preserve (n:=1) (u:=w) (v:=v) (fun j lt => by rwa [show j=0 by omega]) 0 (by decide)

private theorem Level.zeros (h : Level x p r i) (d : Bool) (w : Tape) :
    let f := memory x p r i 0
    let g := memory x p r i (offset x p r i d)
    Post.convert f g (push d w) 0=false ∧ Post.convert g f (push false w) 0=d := by
  obtain ⟨k,_,a⟩ := h.full 0 1 (push d w)
  have eq := a 0 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,memory.zero] at eq
  change source x p r i k=d at eq
  have z := h.coordinates k
  rw [eq] at z
  let f := memory x p r i 0
  let g := memory x p r i (offset x p r i d)
  have first : f k 0=d := (memory.zero ..).trans eq
  have second : g k 0=false := by unfold g;rw [z];rfl
  constructor
  · rw [low (h.convert 0 _).1 _ (f k) first.symm,(h.convert 0 _).2.1]
    exact second
  rw [low (h.convert _ 0).1 _ (g k) second.symm,(h.convert _ 0).2.1]
  exact first

theorem Level.undo (h : Level x p r i) (d : Bool) (w : Tape) :
    restore x p r i d (advance x p r i d w)=w ∧
      advance x p r i d (restore x p r i d w)=w := by
  unfold restore advance sectionMap
  constructor
  · rw [rebuild _ (h.zeros d w).1,(h.convert 0 _).2.2];rfl
  rw [rebuild _ (h.zeros d w).2,(h.convert _ 0).2.2];rfl

theorem Level.head (h : Level x p r i) (d : Bool) (w : Tape) :
    advance x p r i d w 0=(w 0 ^^ d) := by
  obtain ⟨q,_,a⟩ := h.full 0 2 (push d w)
  have e := a 0
  rw [Nat.mul_zero,Nat.add_zero] at e
  have first : source x p r i q=d := (memory.zero ..).symm.trans (e 0 (by decide))
  have second : target x p r i q=w 0 := (memory.one ..).symm.trans (e 1 (by decide))
  have f := h.simulates q
  rw [action,memory.zero,first] at f
  have g := congrFun f 0
  rw [memory.zero,h.pass,h.cnot,first,second] at g
  rw [low (h.forward d) w (tail (memory x p r i 0 q)) (e 1 (by decide)).symm,g]

end Rule30.Transit.Link
