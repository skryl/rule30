import Rule30.CompassRingColorTail

/-!
Compile any finite alarm on record colours into a single left-to-right
scan of the original word. Delay at most one symbol when reading.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
open Pulse (Word)
open Queue.Filter (Machine)

def observable (L : Word → Prop) :=
  ∃ S : Type, Nonempty (Count S) ∧ ∃ m : Machine S Nat,
    ∀ w, observed m (code.row w) ↔ L w

def regular (L : Word → Prop) :=
  ∃ S : Type, Nonempty (Count S) ∧ ∃ (init : S) (step : S → Bool → S) (flag : S → Bool),
    ∀ w : Word, flag (w.foldl step init)=true ↔ L w

abbrev Disk (S : Type) := Option S × Fin 3 × Option Bool

variable {S : Type} (m : Machine S Nat) (c : Count S)

def limit : Count (Disk S) := c.extra.pair ((Count.fin 3).pair Count.bit.extra)
def begin : Disk S := (some m.start,0,none)
def next (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩

def send : Disk S → Option Bool → Disk S
  | (v,i,none),h => (v,i,h)
  | (v,i,some b),h => (m.read v (block i.val b h),next i,h)

def write (d : Disk S) (b : Bool) := send m d (some b)
def final (d : Disk S) :=
  let y := send m d none
  checkTail m c y.2.1.val y.1

theorem pending (v : Option S) (i : Fin 3) (b : Bool) (w : Word) :
    raises m (launch (next i).val w) (m.read v (block i.val b w.head?)) ↔
    raises m (launch i.val (b::w)) v := by
  rw [piece]
  exact cycle_iff m (by simp [next]) w _

theorem process (w : Word) (v : Option S) (i : Fin 3) (b : Option Bool) :
    final m c (w.foldl (write m) (v,i,b))=true ↔
      raises m (launch i.val (b.toList++w)) v := by
  induction w generalizing v i b with
  | nil =>
    rw [List.foldl_nil,final,checked]
    cases b with
    | none => rfl
    | some b => exact pending m v i b []
  | cons a w ih =>
    rw [List.foldl_cons,write]
    cases b with
    | none => exact ih v i (some a)
    | some b =>
      rw [send,ih]
      exact pending m v i b (a::w)

theorem compiler (w : Word) :
    final m c (w.foldl (write m) (begin m))=true ↔ observed m (code.row w) := by
  rw [begin,process,encoded]
  rfl

theorem upper {L : Word → Prop} (a : observable L) : regular L := by
  obtain ⟨S,⟨c⟩,m,h⟩ := a
  exact ⟨Disk S,⟨limit c⟩,begin m,write m,final m c,fun w => (compiler m c w).trans (h w)⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
