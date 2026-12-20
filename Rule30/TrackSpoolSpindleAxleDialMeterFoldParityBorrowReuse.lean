import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowGate

/-!
The upper output is physical working storage. Changing just that
generated bit changes the input to every later subtraction. All
of those visits still use the original, unmodified release pulse.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

def store (x : Row) (j : Int) : Row := fun i=>if i=j-176 then !x i else x i
def time (i : Nat) := readAt i+27
def trial (x : Row) (j : Int) (i k : Nat) :=
  frame (store (frame x (time i)) j) (readAt k-time i)

variable {x y : Row} {j : Int} {h p l v : Bool} {i n k : Nat}

theorem only (x : Row) (j : Int) :
    store x j (j-176)=(!x (j-176)) ∧ (∀i,i≠j-176 → store x j i=x i) ∧
    Rightmost (store x j) x (j-176) := by
  have a : store x j (j-176)=(!x (j-176)) := if_pos rfl
  exact ⟨a,fun _ l=>if_neg l,by rw [a];cases x (j-176) <;> decide,
    fun _ l=>if_neg (by omega)⟩

theorem reread (g : Has x (j-176) 48 (old h p l v false)) (a : Rightmost y x (j-176)) :
    Has y (j-176) 48 (old (!h) p l v false) := by
  have same : ∀h p l v : Bool,∀i : Fin 48,
      (old (!h) p l v false).testBit i.val=
        if i.val=0 then !(old h p l v false).testBit i.val else (old h p l v false).testBit i.val :=
    by decide +kernel
  intro r u
  rw [same h p l v ⟨r,u⟩]
  change (if r=0 then _ else _)=_
  simp only [g r u]
  split
  next eq =>
    rw [eq,Int.natCast_zero,Int.add_zero]
    exact (show ∀x y : Bool,y≠x → (!x)=y by decide) _ _ a.1
  next eq => exact (a.2 _ (by omega)).symm

theorem Okay.later (g : Okay x j (64*n) v) (a : i<k) (u : k≤n) :
    Operation (trial x j i k) j (!upper k) (parity k) (hit k n v) := by
  have f := Ruler.front (only (frame x (time i)) j).2.2 (readAt k-time i)
  rw [←Ruler.add,show time i+(readAt k-time i)=readAt k by
    unfold time readAt poll;omega] at f
  simpa [trial,hit] using act (reread (g.ready u) f)

theorem Okay.reuse (g : Okay x j (64*n) v) (a : i<k) (u : k≤n) :
    let y := frame x (time i)
    let z := trial x j i k
    let c := hit k n v
    y (j-176)=moved (upper i) (parity i) (hit i n v) ∧
    store y j (j-176)=(!y (j-176)) ∧ (∀r,r≠j-176 → store y j r=y r) ∧
    frame z 16 (j-176)=(!upper k) ∧
    frame z 27 (j-176)=(!moved (upper k) (parity k) c) ∧
    frame z 23 (j-169)=(parity k ^^ c) := by
  have o := (g.use (k:=i) (by omega)).1.2.2.2.2.2.1
  have q := g.later a u
  have r := q.2.2.2.2.2.1
  rw [show moved (!upper k) (parity k) (hit k n v)=
    (!moved (upper k) (parity k) (hit k n v)) from
    (show ∀h p c : Bool,moved (!h) p c=(!moved h p c) by decide) _ _ _] at r
  rw [←Ruler.add] at o
  exact ⟨o,(only _ _).1,(only _ _).2.1,q.1,r,q.2.2.2.1⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
