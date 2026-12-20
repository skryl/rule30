import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadPass

/-!
Grow a known prefix at a driven ray. A high final bit makes its
right neighbor irrelevant for one more output cell. No bound
on the as-yet unknown part of the orbit is required.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
open Packet (Has)
open Plan.Packed (update update_bit)
set_option maxRecDepth 6300
set_option maxHeartbeats 2350000

abbrev Span := Nat × Nat
def reach (n a : Nat) := if 0<n ∧ a.testBit (n-1) then n+1 else n
def extend (s : Span) (p : Op) : Span :=
  (reach s.1 s.2,Plan.Packed.update 1 (Plan.Packed.join 1 2 (digit p) s.2))
def Known (x : Row) (t : Nat) (j : Int) (s : Span) :=
  Has (ray x t) (j+1) s.1 s.2

variable {x : Row} {t : Nat} {j : Int} {p : Op} {s : Span} {w : List Op}

theorem edge (e : port x t j=p) : Has (ray x t) (j-1) 2 (digit p) := by
  have d : (digit p).testBit 0=p.1 ∧ (digit p).testBit 1=p.2 := by
    obtain ⟨a,b⟩ := p;cases a <;> cases b <;> decide
  intro i l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [d.1,show j-1+↑(0:Nat)=j-1 by omega,←e];rfl
  · rw [d.2,show j-1+↑(1:Nat)=j by omega,←e];rfl

theorem Known.step (h : Known x t j s) (e : port x t j=p) :
    Known x (t+1) j (extend s p) := by
  let r := Plan.Packed.join 1 2 (digit p) s.2
  have v : Has (ray x t) (j-1) (2+s.1) r :=
    (edge e).append (by rw [show j-1+↑(2:Nat)=j+1 by omega];exact h)
  intro i l
  change i<reach s.1 s.2 at l
  have z : i≤s.1 := by unfold reach at l;split at l <;> omega
  have a := update_bit (L:=1) (i:=i) (j:=0) r
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,
    v i (by omega),v (i+1) (by omega)] at a
  change (Plan.Packed.update 1 r).testBit i=_
  rw [a,Carrier.advance,
    show j+1+↑i-2=j-1+↑i by omega,
    show j+1+↑i-1=j-1+↑(i+1:Nat) by omega]
  by_cases g : i<s.1
  · rw [v (i+2) (by omega),show j-1+↑(i+2:Nat)=j+1+↑i by omega]
  have f : 0<s.1 ∧ s.2.testBit (s.1-1) := by
    unfold reach at l;split at l <;> first | assumption | omega
  have b : ray x t (j-1+↑(i+1:Nat))=true := by
    rw [show j-1+↑(i+1:Nat)=j+1+↑(s.1-1:Nat) by omega]
    exact (h _ (by omega)).symm.trans f.2
  rw [b]
  simp [localRule]

theorem Known.sweep (h : Known x t j s) (g : Feed x t j w) :
    Known x (t+w.length) j (w.foldl extend s) := by
  induction w generalizing s t with
  | nil => exact h
  | cons a w ih =>
    rw [Feed] at g
    rw [List.length_cons,List.foldl_cons,show t+(w.length+1)=t+1+w.length by omega]
    exact ih (h.step g.1) g.2

def nibble (a i : Nat) : Bits :=
  (a.testBit i,a.testBit (i+1),a.testBit (i+2),a.testBit (i+3))
def unpack (a : Nat) : Panel := ((nibble a 0,nibble a 4),nibble a 8,nibble a 12)

theorem Known.panel (h : Known x t j s) (l : 16≤s.1) : sample x t j=unpack s.2 := by
  have n (i : Nat) (a : i+4≤16) : read4 x t (j+↑i)=nibble s.2 i := by
    rw [read4,nibble,h i (by omega),h (i+1) (by omega),
      h (i+2) (by omega),h (i+3) (by omega)]
    simp only [Prod.mk.injEq]
    repeat first | apply And.intro | congr 1;omega
  rw [sample,read8,read8,unpack,show j+8+4=j+↑(12:Nat) by omega,
    n 12 (by omega),show j+8=j+↑(8:Nat) by omega,n 8 (by omega),show j+4=j+↑(4:Nat) by omega,n 4 (by omega)]
  have u := n 0 (by omega)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [u]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
