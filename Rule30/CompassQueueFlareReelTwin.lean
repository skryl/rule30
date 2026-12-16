import Rule30.CompassQueueFlareReelLatchBridge

/-! Two complementary input pairs for the ordinary cyclic tag program (00,01). Both choices act independently on disjoint literal cells of a common period-143 background. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

/-- Seven physical input sites use a single literal each. No computed count or
decision about the pair of inputs is supplied. -/
def row (a b : Bool) : Row := fun x =>
  if x=6 then b else if x=7 ∨ x=10 ∨ x=11 then !b else
  if x=9 then !a else if x=13 ∨ x=15 then a else bare x
def lane (a b : Bool) := run (row a b)
def init (a b : Bool) := input [a,b]

def code : Encoding where
  left.bits := List.ofFn fun i : Fin 143 => bit (43-↑i.val)
  left.positive := by rw [List.length_ofFn];decide
  right.bits := List.ofFn fun i : Fin 143 => bit (54+↑i.val)
  right.positive := by rw [List.length_ofFn];decide
  start _ := 6
  data w := List.ofFn fun i : Fin 10 =>
    row (w[1]?.getD false) (w[3]?.getD false) (6+↑i.val)

theorem encoded (a b : Bool) : code.row (init a b)=row a b := by
  funext x
  have p : (init a b)[1]?.getD false=a := rfl
  have q : (init a b)[3]?.getD false=b := rfl
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,row,
      if_neg (by omega : x≠6),if_neg (by omega : ¬(x=7 ∨ x=10 ∨ x=11)),
      if_neg (by omega : x≠9),if_neg (by omega : ¬(x=13 ∨ x=15)),bare]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,p,q]
    rw [show 6+↑(x-6).toNat=x by omega]
  rename_i h
  rw [List.length_ofFn] at h
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,row,
    if_neg (by omega : x≠6),if_neg (by omega : ¬(x=7 ∨ x=10 ∨ x=11)),
    if_neg (by omega : x≠9),if_neg (by omega : ¬(x=13 ∨ x=15)),bare]
  exact same (by omega)

theorem literal (a b : Bool) :
    let f := code.row (init a b)
    [f 9,f 13,f 7,f 6]=init a b := by rw [encoded];rfl

theorem full : row true true=bare := by
  funext i
  by_cases h : i=6 ∨ i=7 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=13 ∨ i=15
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem both : Pool (lane true true) := by
  intro t i _
  rw [lane,full]
  exact Mill.Socket.orbit t i

def image (a b : Bool) : Nat :=
  0x3a3bdf23c1cdcca43cb ^^^ (if a then 0 else 0x288000000000) ^^^
    (if b then 0 else 0x33000000000)

private theorem table : ∀a b : Bool,∀i : Fin 75,
    (image a b).testBit i.val=row a b (-30+↑i.val) := by decide +kernel

theorem packed (a b : Bool) : Has (row a b) (-30) 75 (image a b) :=
  fun i l => table a b ⟨i,l⟩

def sample (a b : Bool) (t : Nat) : Row := fun x =>
  (evolve (image a b) t).testBit (x+30-↑t).toNat

theorem exact_sample (a b : Bool) {y : Int} (l : t≤17) (e : 0≤y) (u : y≤21) :
    lane a b t y=sample a b t y := by
  have h := ((packed a b).after t (m:=75-2*t) (by omega)) (y+30-↑t).toNat (by omega)
  rw [show -30+↑t+↑(y+30-↑t).toNat=y by omega] at h
  exact h.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
