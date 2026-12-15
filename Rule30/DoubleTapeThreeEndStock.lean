import Rule30.DoubleTapeThreeEndPeak

/-! Keep the cut aligned after every inverse. Each additional card
costs at most 4141 lower sites. All inputs share the same exterior. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
open Ruler
set_option Elab.async false

variable {x y : Row} {s : Script} {q z : State} {k : Key} {i t n : Nat}

open Two.Feedback.Five

def spanLeft (n : Nat) := 74+4141*n
def Tail (x : Row) (n : Nat) := ∀ i< -↑(spanLeft n), x i=stock 0 (i-2)

theorem preimage (h : Tail y n) : Edge (base y) 404 (-↑(spanLeft n)-404) 25 := by
  constructor
  · unfold spanLeft;omega
  intro r hi
  have a := (base.full y).2 (r+404) (by unfold spanLeft at hi;omega)
  rw [Guarded.after,shift,show r+404+ -(↑(404:Nat))=r by omega,
    h _ (by omega)] at a
  rw [a,stock,stock]
  apply bit.same
  omega

theorem one (h : Tail y n) (k : Key) : Tail (make k y) (n+1) := by
  have low := (rewind (n:=80) (preimage h)).2
  rw [Ruler.origin] at low
  intro j hi
  unfold spanLeft at hi
  rw [make,if_pos (by omega)]
  exact low j (by unfold spanLeft;omega)

theorem packed (s : Script) (i n : Nat) : Tail (load s i n) n := by
  induction n generalizing i with
  | zero =>
    intro j lo
    unfold spanLeft at lo
    rw [load,last,card,if_pos (by omega)]
  | succ n ih => exact one (ih (i+1)) (s i)

def cut (n : Nat) : Int := -2-↑(spanLeft n)

def west : Period := ⟨List.ofFn (fun i : Fin 101 => stock 0 (-77-i.val)),by rw [List.length_ofFn];decide⟩

theorem lower_stock (p : Script) (q : State) {j : Int} (lo : j<cut n) :
    west.read (cut n-j-1).toNat=mount p q n j := by
  rw [mount,if_pos (by unfold cut at lo;omega),packed _ _ _ _ (by unfold cut at lo;omega),
    Period.read]
  simp only [west,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
  apply bit.same
  unfold cut spanLeft at *
  omega

theorem upper_stock (p : Script) (q : State) (n : Nat) {j : Int} (hi : 22≤j) :
    mount p q n j=false := by
  have h := input.blank p q j hi
  rw [input,if_neg (by omega)] at h
  rwa [mount,if_neg (by omega)]

@[irreducible] def rawSize (n : Nat) := spanLeft n+24

def rawEncoder (f : List Bool → Script) (a : List Bool → State) (b : List Bool → Nat) :
    Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start w := cut (b w)
  data w := List.ofFn fun i : Fin (rawSize (b w)) =>
    mount (f w) (a w) (b w) (cut (b w)+i.val)

theorem rawPhysical (f : List Bool → Script) (a : List Bool → State) (b : List Bool → Nat)
    (w : List Bool) :
    (rawEncoder f a b).row w=mount (f w) (a w) (b w) := by
  funext j
  simp only [Encoding.row,rawEncoder,List.length_ofFn]
  split
  · exact lower_stock _ _ (by assumption)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rw [upper_stock _ _ _ (by unfold cut rawSize at *;omega)]
  simp [Period.read]

def start (n : Nat) := cut (8*n+1)

theorem left (p : Program) (q : State) {j : Int} (lo : j<start n) :
    west.read (start n-j-1).toNat=row p q n j := lower_stock _ _ lo

theorem right (p : Program) (q : State) (n : Nat) {j : Int} (hi : 22≤j) :
    row p q n j=false := upper_stock _ _ _ hi

def patchSize (n : Nat) := rawSize (8*n+1)

def encoder (f : List Bool → Program) (a : List Bool → State) (b : List Bool → Nat) :=
  rawEncoder (fun w => Sync.stream (f w)) a (fun w => 8*b w+1)

theorem physical (f : List Bool → Program) (a : List Bool → State) (b : List Bool → Nat)
    (w : List Bool) :
    (encoder f a b).row w=row (f w) (a w) (b w) := rawPhysical _ _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
