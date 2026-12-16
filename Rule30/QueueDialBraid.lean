import Rule30.QueueDialLadder

/-! Equal-width inverse images of 00 and 10 for the Square program.
All prior passes are full cyclic-tag regenerations, regardless of
the values of the two independent source bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Compass.Pulse (Word)
open Ladder (Emits separate u init)

inductive Valid : Word → Prop
  | nil : Valid []
  | low {w : Word} : Valid w → Valid (false::w)
  | high {w : Word} : Valid w → Valid (true::false::w)

def expand : Word → Word
  | [] => []
  | false::w => false::true::false::false::expand w
  | true::_::w => true::false::expand w
  | [true] => [true,false]

variable {w : Word}

theorem lifted (h : Valid w) : Emits (expand w) w := by
  induction h with
  | nil => intro w;simp [expand,iterateSource]
  | low _ ih => exact separate (Ladder.generated 0) ih
  | high _ ih => exact separate Ladder.copies ih

theorem well (h : Valid w) : Valid (expand w) := by
  induction h with
  | nil => exact .nil
  | low _ ih => exact .low (.high (.low ih))
  | high _ ih => exact .high ih

theorem even (h : Valid w) : (expand w).length%2=0 := by
  induction h with
  | nil => rfl
  | low _ ih => simp only [expand,List.length_cons];omega
  | high _ ih => simp only [expand,List.length_cons];omega

theorem longer (h : Valid w) : w.length≤(expand w).length := by
  induction h with
  | nil => exact Nat.le_refl _
  | low _ ih => simp only [expand,List.length_cons];omega
  | high _ ih => simp only [expand,List.length_cons];omega

theorem filled (h : Valid w) (n : Nat) : Valid (w++List.replicate n false) := by
  induction h with
  | nil =>
    rw [List.nil_append]
    induction n with
    | zero => exact .nil
    | succ n ih => exact .low ih
  | low _ ih => exact .low ih
  | high _ ih => exact .high ih

theorem blank (n : Nat) (e : n%2=0) : Emits (List.replicate n false) [] := by
  intro w
  rw [List.length_replicate,List.append_nil,show n=2*(n/2) by omega]
  exact Ladder.discard ..

def block : Nat → Bool → Word
  | 0,b => [b,false]
  | n+1,b =>
    let x := expand (block n b)
    let y := expand (block n (!b))
    x++List.replicate (y.length-x.length) false

variable (n : Nat) (b : Bool)

theorem valid : Valid (block n b) := by
  induction n with
  | zero =>
    cases b
    · exact .low (.low .nil)
    exact .high .nil
  | succ n ih => exact filled (well ih) _

theorem prepared : Emits (block (n+1) b) (block n b) := by
  have a := even (valid n b)
  have z := even (valid n (!b))
  have g := separate (lifted (valid n b))
    (blank ((expand (block n (!b))).length-(expand (block n b)).length) (by omega))
  rwa [List.append_nil] at g

theorem starts : ∃v : Word,block n b=b::v := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih
    rw [block,h]
    cases b <;> cases v
    all_goals try exact ⟨_,rfl⟩

theorem equal : (block n b).length=(block n false).length := by
  cases b
  · rfl
  cases n
  · rfl
  rename_i n
  simp only [block,Bool.not_true,Bool.not_false,List.length_append,List.length_replicate]
  omega

def tape (n : Nat) (x y : Bool) :=
  u n ++ block n x ++ block n y ++ u n ++ Ladder.pair
def size (n : Nat) := (tape n false false).length

variable (x y : Bool)

theorem width : (tape n x y).length=size n := by
  unfold size tape
  simp only [List.length_append,equal n x,equal n y]

theorem grows : size n<size (n+1) := by
  have a := longer (valid n false)
  simp only [size,tape,List.length_append,Ladder.growth,block,List.length_replicate]
  omega

theorem regenerate : Emits (tape (n+1) x y) (tape n x y) := by
  have a := Ladder.generated n
  exact separate (separate (separate (separate a (prepared n x)) (prepared n y)) a) Ladder.copies

theorem round :
    iterateSource CTS.next (init (tape (n+1) x y)) (size (n+1))=init (tape n x y) := by
  simpa only [List.append_nil,List.nil_append,width] using regenerate n x y []

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
