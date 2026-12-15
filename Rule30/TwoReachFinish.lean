import Rule30.TwoReachFinishPatch

/-!
A live final instruction pair steers a reusable physical interface.
Both branch outcomes admit the same continuation. The run on the
edited row starts at the intervention time, in the original spatial
coordinates.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five
open Rule30.Two.Feedback.Five (Device)
open Ray (Label Table)
open Recurrent (frame toggle)
open Adaptive (Card)
open Routing.Op (Pins)

variable {m : Nat}

def date (t : Nat) (q : Label m) (n k : Nat) (ds : List Card) (b : Bool) :=
  13*(price t q (earlier n+1)+10)+2+lag k ds b

def address (t : Nat) (q : Label m) (n k : Nat) (ds : List Card) (b : Bool) : Int :=
  2-6*((price t q (earlier n+1):Int)+10)+lag k ds b-width k ds

theorem separation (t : Nat) (q : Label m) (n k : Nat) (ds : List Card) :
    date t q n k ds true=date t q n k ds false+gap k ds ∧
    address t q n k ds true=address t q n k ds false+gap k ds ∧
    0<gap k ds := by
  obtain ⟨h,g⟩ := slower k ds
  unfold date address
  omega

def cut (t : Nat) (q : Label m) (n : Nat) : Int := 7-6*(price t q (earlier n):Int)
def edit (t : Nat) (q : Label m) (n : Nat) (x : Row) :=
  toggle (run x (onset t q n)) (cut t q n)

theorem one (t : Nat) (q : Label m) (n : Nat) (x : Row) (j : Int) :
    edit t q n x j≠run x (onset t q n) j ↔ j=cut t q n := by
  by_cases h : j=cut t q n <;> simp [edit,toggle,h]

def field (x : Row) (u : Nat) (a : Int) : Row := fun j => run x u (a+j)

theorem placed (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool)
    (k : Nat) (ds : List Card) (b : Bool) (x : Row) :
    arrival k ds b (send x (device t p s n g))=
      field x (date t s.pc n k ds b) (address t s.pc n k ds b) := by
  funext j
  rw [coordinate,length]
  dsimp only [field,date,address]
  congr 1;omega

private theorem congr_run (x : Row) {i j : Int} {u v : Nat} (h : u=v) (w : i=j) :
    run x u i=run x v j := by rw [h,w]

theorem replaced (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool)
    (k : Nat) (ds : List Card) (b : Bool) (x : Row) :
    arrival k ds b (send (toggle (frame x (front t p s n).cost) 7) (terminal t p s n g))=
      field (edit t s.pc n x) (date t s.pc n k ds b-onset t s.pc n) (address t s.pc n k ds b) := by
  have a : toggle (frame x (front t p s n).cost) 7=
      fun j => edit t s.pc n x (j-6*(price t s.pc (earlier n):Int)) := by
    funext j
    rw [front,lead_cost]
    simp [frame,edit,toggle,onset,cut]
  have l := length t p s n g
  rw [device,Device.cost_seq,front,lead_cost] at l
  funext j
  rw [coordinate,a]
  dsimp only [field,date,address,onset]
  rw [Recurrent.translate]
  exact congr_run _ (by omega) (by omega)

structure Ready (ds : List Card) (b : Bool) (z : Row) : Prop where
  data : z 0=b
  guard : z 1=true
  same : Pins z (Adaptive.cells ds) (Adaptive.tape ds)
  valid : Adaptive.Valid z ds
  result : Guarded.after z (Adaptive.ticks ds b) (Adaptive.cells ds) 0=Adaptive.compute ds b

theorem Timed.resume {k : Nat} {ds : List Card} {b : Bool} {z : Row} (h : Timed k ds b z) :
    Ready ds b (arrival k ds b z) := ⟨h.sent,h.guard,h.tape,h.ready,h.answer⟩

theorem run_ready (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (k : Nat) (ds : List Card) :
    let b := yes p s n g
    Ready ds b (field (board t p s n g k ds) (date t s.pc n k ds b) (address t s.pc n k ds b)) := by
  have h := (execute t p s n g k ds).resume
  rw [placed] at h
  exact h

theorem edit_ready (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (k : Nat) (ds : List Card)
    (h : (origin t p s n).val.testBit 1=true) :
    let b := output t p s n g (Register.swap (origin t p s n))
    let x := board t p s n g k ds
    Ready ds b (field (edit t s.pc n x) (date t s.pc n k ds b-onset t s.pc n)
      (address t s.pc n k ds b)) := by
  have a := (revise t p s n g k ds h).resume
  rw [replaced] at a
  exact a

theorem Select.travels (t i : Nat) (b : Bool) (h : 0<t) (k : Nat) (ds : List Card) :
    let x := board t table (start t i b) (horizon i) (halt table) k ds
    let n := horizon i
    let q : Label 2 := 0
    Ready ds b (field x (date t q n k ds b) (address t q n k ds b)) ∧
    Ready ds (!b) (field (edit t q n x) (date t q n k ds (!b)-onset t q n)
      (address t q n k ds (!b))) := by
  have a := run_ready t table (start t i b) (horizon i) (halt table) k ds
  have c := edit_ready t table (start t i b) (horizon i) (halt table) k ds (enabled _ _ _ h)
  dsimp only at a c
  rw [answer _ _ _ h] at a
  rw [exchange _ _ _ h] at c
  exact ⟨a,c⟩

end Rule30.Two.Reach.High.Finish
