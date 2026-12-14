import Rule30.QuickLibrarySteerCone
import Rule30.Locality
import Rule30.Simulation

/-!
One periodic medium supports motion in either direction. A single cell
next to the leftmost difference selects the direction. Rightward travel
uses 11 ticks per site. Leftward travel uses 65 ticks per 19 sites.
The speed and the register are independent of every more distant cell
on the right.
-/

namespace Rule30.Quick.Seven.Library.Steer
open Packet Plan.Packed

def plate : Nat := 0x616731d99ced277392fc8e7f03e9c0c217
def base (i : Int) := plate.testBit (i%137).toNat
def wall (j : Int) : Row := fun i => base (i-j)

theorem cycle (i : Int) : base (i+137)=base i := by
  unfold base
  rw [show (i+137)%137=i%137 by omega]

theorem step_wall (j : Int) : step (wall j)=wall (j+25) := by
  have grid : ∀ r : Fin 137,
      localRule (base (↑r.val-1)) (base ↑r.val) (base (↑r.val+1))=base (↑r.val-25) := by
    decide +kernel
  funext i
  have h := grid ⟨((i-j)%137).toNat,by omega⟩
  simp only [step,wall,base] at h ⊢
  rwa [show (↑((i-j)%137).toNat-1)%137=(i-1-j)%137 by omega,
    show (↑((i-j)%137).toNat:Int)%137=(i-j)%137 by omega,
    show (↑((i-j)%137).toNat+1)%137=(i+1-j)%137 by omega,
    show (↑((i-j)%137).toNat-25)%137=(i-(j+25))%137 by omega] at h

theorem run_wall (j : Int) (t : Nat) : run (wall j) t=wall (j+25*↑t) := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run,ih,step_wall,show j+25*↑t+25=j+25*↑(t+1) by omega]

def dur (east : Bool) := if east then 11 else 65
def move (east : Bool) : Int := if east then 1 else -19
def width (east : Bool) := if east then 32 else 4
def body (east : Bool) : Nat := if east then 0xaa9c7f2a else 8

structure Present (x : Row) (j : Int) (east : Bool) : Prop where
  below : ∀ i<j, x i=wall j i
  window : Has x j (width east) (body east)

variable {x : Row} {j : Int} {east : Bool}

theorem Present.read (h : Present x j east) : x j=false ∧ x (j+1)=east := by
  have p := h.window 0 (by cases east <;> decide)
  have q := h.window 1 (by cases east <;> decide)
  rw [Int.natCast_zero,Int.add_zero] at p
  rw [Int.natCast_one] at q
  rw [←p,←q]
  cases east <;> decide

theorem Present.first (h : Present x j east) :
    (∀ i<j, x i=wall j i) ∧ x j≠wall j j := by
  refine ⟨h.below,?_⟩
  rw [h.read.1,wall,Int.sub_self]
  decide

theorem Present.shield (h : Present x j east) (t : Nat) (i : Int) (lt : i+↑t<j) :
    run x t i=wall (j+25*↑t) i := by
  rw [←run_wall]
  exact light_cone (fun k _ _ => h.below k (by omega))

/- Each checkpoint specifies a duration and a retained prefix length.
Check every fresh extension needed to certify that prefix. -/
private def valid (size target n a : Nat) : List (Nat × Nat) → Bool
  | [] => decide (size≤n) && agree size a target
  | (t,m)::xs =>
    Cone.test n a t m &&
    valid size target m (evolve a t) xs

private def total : List (Nat × Nat) → Nat
  | [] => 0
  | (t,_)::xs => t+total xs

private theorem certified {size target n a : Nat} {xs : List (Nat × Nat)}
    (h : Has x j n a) (v : valid size target n a xs=true) :
    Has (run x (total xs)) (j+↑(total xs)) size target := by
  induction xs generalizing x j n a with
  | nil =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    simpa [run,total] using h.replace v.1 v.2
  | cons p xs ih =>
    obtain ⟨t,m⟩ := p
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    have keep := Cone.sound h v.1
    rw [total,run_add,Int.natCast_add,←Int.add_assoc]
    exact ih keep v.2

private def plan (east : Bool) : List (Nat × Nat) :=
  if east then [(11,44)]
  else [(8,124),(11,109),(10,97),(4,93),(11,79),(2,77),(13,59),(6,51)]

private def left (east : Bool) : Nat :=
  if east then 0xc2ce6 else 0xc2ce63b339da4ee725f91cfe07d38184
private def retained (east : Bool) := if east then 12 else 46
private def finalLeft (east : Bool) :=
  left east >>> (2*dur east-retained east)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
private theorem check : ∀ b : Bool,
    valid (retained b+width b) (join 1 (retained b) (finalLeft b) (body b))
      (2*dur b+width b) (join 1 (2*dur b) (left b) (body b)) (plan b)=true := by
  decide +kernel

private theorem before : ∀ b : Bool, ∀ i : Fin (2*dur b),
    (left b).testBit i.val=base (↑i.val-↑(2*dur b:Nat)) := by decide +kernel

private theorem after : ∀ b : Bool, ∀ i : Fin (retained b),
    (finalLeft b).testBit i.val=base (↑i.val-↑(retained b)) := by decide +kernel

private theorem aligns (j : Int) (east : Bool) :
    wall (j+25*↑(dur east))=wall (j+move east) := by
  funext i
  unfold wall base
  cases east <;> simp only [dur,move,Bool.false_eq_true,↓reduceIte] <;> congr 2 <;> omega

private theorem transition {a : Nat} (h : ∀ i<j, x i=wall j i)
    (w : Has x j (width east) a)
    (ok : valid (retained east+width east) (join 1 (retained east) (finalLeft east) (body east))
      (2*dur east+width east) (join 1 (2*dur east) (left east) a) (plan east)=true) :
    Present (run x (dur east)) (j+move east) east := by
  let s := j-↑(2*dur east:Nat)
  have head : Has x s (2*dur east) (left east) := by
    intro i hi
    rw [h _ (by unfold s;omega),wall,show s+↑i-j=↑i-↑(2*dur east:Nat) by unfold s;omega]
    exact before east ⟨i,hi⟩
  have win := w
  rw [show j=s+↑(2*dur east:Nat) by unfold s;omega] at win
  have out := certified (head.append win) ok
  rw [show total (plan east)=dur east by cases east <;> decide] at out
  obtain ⟨lo,hi⟩ := out.split
  have addr : s+↑(dur east)+↑(retained east)=j+move east := by
    unfold s
    cases east <;> simp [retained,dur,move] <;> omega
  rw [addr] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases far : i+↑(dur east)<j
  · have e : run x (dur east) i=run (wall j) (dur east) i :=
      light_cone (fun k _ _ => h k (by omega))
    rw [e,run_wall,aligns]
  let k := (i-(s+↑(dur east))).toNat
  have pos : s+↑(dur east)+↑k=i := by unfold k s;omega
  have hk : k<retained east := by omega
  rw [←pos,←lo k hk,wall,show s+↑(dur east)+↑k-(j+move east)=↑k-↑(retained east) by omega]
  exact after east ⟨k,hk⟩

theorem Present.next (h : Present x j east) :
    Present (run x (dur east)) (j+move east) east :=
  transition h.below h.window (check east)

/-- A second four-cell entrance joins the same westbound state. -/
theorem west_entry (h : ∀ i<j, x i=wall j i) (w : Has x j 4 4) :
    Present (run x 65) (j-19) false :=
  transition (east:=false) (a:=4) h w (by decide +kernel)

theorem Present.repeat (h : Present x j east) (k : Nat) :
    Present (run x (dur east*k)) (j+move east*↑k) east := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_succ,Int.mul_add,Int.mul_one,←Int.add_assoc]
    exact ih.next

/-- Both directions consume 420 rays. The two physical displacements
differ by one spatial period and so do the two elapsed times. -/
theorem Present.packet (h : Present x j east) (k : Nat) :
    Present (run x ((if east then 462 else 325)*k))
      (j+(if east then 42 else -95)*↑k) east := by
  cases east
  · have y := h.repeat (5*k)
    simp only [dur,move,Bool.false_eq_true,↓reduceIte] at y ⊢
    rwa [show 65*(5*k)=325*k by omega,show (-19:Int)*↑(5*k)= -95*↑k by omega] at y
  · have y := h.repeat (42*k)
    simp only [dur,move,↓reduceIte] at y ⊢
    rwa [show 11*(42*k)=462*k by omega,show (1:Int)*↑(42*k)=42*↑k by omega] at y

end Rule30.Quick.Seven.Library.Steer
