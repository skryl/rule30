import Rule30.WatchHeadFeedExterior
import Rule30.Quad.GliderChoiceDrift

/-!
Sample the same two rays repeatedly. The lower ray is twelve cells
below the upper one. Before the final sample the two are 10. In the
final sample exactly one changes. The next tick replies at the same
physical site, and seven ticks later both rays are restored.
-/
namespace Rule30.HeadFeed
open Ruler (frame add origin)
open HeadRates (shift)
open Quad.Glider.Choice (Probe)

def address (j : Int) (b : Bool) := if b then j-12 else j
def span (b : Bool) (m : Nat) := if b then m else 0

structure Slot (x : Row) (j : Int) (b z : Bool) : Prop where
  low : x (j-12)=(!b || !z)
  high : x j=(!b && z)
  reply : step x (address j b)=z
  reset : frame x 7 (j-12)=true ∧ frame x 7 j=false

def Window (x : Row) (j : Int) (b : Bool) (m : Nat) :=
  ∀ i≤span b m, Slot (frame x (46*i)) j b (i==span b m)

def flag (x : Row) (j : Int) (i : Nat) :=
  frame x (46*i) j || !(frame x (46*i) (j-12))

def distance (x : Row) (j : Int) (m : Nat) := Odometer.first (flag x j) m

variable {x : Row} {j k : Int} {b z : Bool} {m : Nat}

theorem sample (h : Probe x j (!b) z) :
    Slot (frame x 34) (j-29) b z := by
  have p := h.reply
  rw [Quad.Glider.Choice.address_eq,
    show (if !b then j-29 else j-41)=address (j-29) b by
      cases b <;> simp [address] <;> omega,
    show 35=34+1 by decide,add] at p
  constructor
  · rw [show j-29-12=j-41 by omega,h.change.1]
  · exact h.change.2
  · rw [frame,show address (j-29) b-1+↑(1:Nat)=address (j-29) b by omega] at p
    simpa only [run] using p
  rw [←add,show j-29-12=j-41 by omega]
  exact h.after

private theorem moved (v : Row) (k : Int) (t : Nat) :
    run (shift v k) t=shift (run v t) k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [step,shift]
    congr 2 <;> omega

theorem slide (v : Row) (k : Int) (t : Nat) :
    frame (shift v k) t=shift (frame v t) k := by
  funext i
  rw [frame,moved,shift,shift,frame,show i+↑t+k=i+k+↑t by omega]

theorem Slot.slide (h : Slot (shift x j) k b z) : Slot x (k+j) b z := by
  have a := h.low
  have c := h.reply
  have d := h.reset
  rw [shift,show k-12+j=k+j-12 by omega] at a
  change run (shift x j) 1 (address k b)=z at c
  rw [moved,shift,show address k b+j=address (k+j) b by
    cases b <;> simp [address] <;> omega] at c
  rw [HeadFeed.slide,shift,shift,show k-12+j=k+j-12 by omega] at d
  exact ⟨a,h.high,c,d⟩

theorem Window.slide (h : Window (shift x j) k b m) : Window x (k+j) b m := by
  intro i hi
  have u := h i hi
  rw [HeadFeed.slide] at u
  exact u.slide

theorem Window.signal (h : Window x j b m) (i : Nat) (hi : i≤span b m) :
    flag x j i=(i==span b m) := by
  rw [flag,(h i hi).low,(h i hi).high]
  cases b <;> cases i==span _ m <;> rfl

theorem Window.decode (h : Window x j b m) : distance x j m=span b m := by
  have l : span b m≤m := by cases b <;> simp [span]
  have w : flag x j (span b m)=true := by rw [h.signal _ (by omega),beq_self_eq_true]
  obtain ⟨_,a,d⟩ := Odometer.first_spec (flag x j) m
  unfold distance
  by_cases e : Odometer.first (flag x j) m<span b m
  · have u := d ((h.signal _ (by omega)).trans (by simp [Nat.ne_of_lt e]))
    omega
  by_cases e : Odometer.first (flag x j) m=span b m
  · exact e
  rw [a _ (by omega)] at w
  contradiction

theorem Window.now (h : Window x j b m) (pos : 0<m) :
    x (j-12)=true ∧ x j=(!b) ∧ x j=(distance x j m==0) ∧
    frame x 7 (j-12)=true ∧ frame x 7 j=false := by
  have a := h 0 (by omega)
  rw [Nat.mul_zero,origin] at a
  rw [a.low,a.high,h.decode]
  exact ⟨by cases b <;> simp [span,Nat.ne_of_lt pos],
    by cases b <;> simp [span],by cases b <;> simp [span,Nat.ne_of_gt pos],a.reset⟩

theorem Window.write (h : Window x j b m) :
    let y := frame x (46*distance x j m)
    y (address j b)=(!b) ∧ y (address j (!b))=(!b) ∧ step y (address j b)=true ∧
    frame y 7 (j-12)=true ∧ frame y 7 j=false := by
  rw [h.decode]
  have a := h (span b m) (Nat.le_refl _)
  rw [beq_self_eq_true] at a
  refine ⟨?_,?_,a.reply,a.reset⟩
  · cases b <;> simp [address,a.low,a.high]
  cases b <;> simp [address,a.low,a.high]

end Rule30.HeadFeed
