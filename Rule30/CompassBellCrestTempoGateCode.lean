import Rule30.CompassBellCrestTempoGateChain

/-!
A finite tape directs a forward scan. Read zero to visit the next
site, one to skip it. Only sites whose command can change the next
output are visited. The alarm reports a landing exactly at the end.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
open Restart (Bits Past install installed)
open Port (port contact center extent)
open Buffer (spanTime)

def first (k : Nat) := origin (margin k) k
def size (k : Nat) := extent (margin k) (duration k+10)
def date (k : Nat) := contact (margin k) (duration k+10)+20
def send (bs : Bits) : Row := fun i =>
  if i<first bs.length then chain (margin bs.length) bs i
  else (word true).testBit (i-first bs.length).toNat

theorem outer (bs : Bits) : Past (send bs) (Restart.base (size bs.length)) := by
  intro i hi
  rw [send,if_pos (by unfold first origin port center;unfold Restart.base at hi;omega)]
  exact west _ _ i hi

def code := install (fun w => size w.length) (fun w => first w.length+10) send

theorem initial (w : Bits) : State (code.row w) (margin w.length) true w := by
  have h := Restart.installed (size:=fun v => size v.length)
    (endAt:=fun v => first v.length+10) (row:=send) (w:=w) (outer w)
  change ∀i,i<first w.length+10 → code.row w i=send w i at h
  constructor
  · change Strip _ (first w.length) 10 _
    intro i hi
    rw [h _ (by omega),send,if_neg (by omega),
      show (first w.length+↑i-first w.length).toNat=i by omega]
  change ∀ i<first w.length,code.row w i=_
  intro i hi
  rw [h _ (by omega),send,if_pos hi]

theorem bounds (w : Bits) :
    first w.length=964+107*↑w.length ∧ date w.length=6287+689*w.length ∧
      (code.data w).length=26076+2863*w.length := by
  simp only [code,install,List.length_ofFn]
  unfold first origin port center date size extent contact duration margin spanTime Restart.base
  omega

def lands : Bits → Bool
  | [] => true
  | false::bs => lands bs
  | [true] => false
  | true::_::bs => lands bs

theorem runScan (w : Bits) : execute true w=lands w := by
  induction w using lands.induct with
  | case1 => rfl
  | case2 _ ih => exact ih
  | case3 => rfl
  | case4 b bs ih =>
    rw [execute,execute,show nand (nand true true) b=true by cases b <;> rfl]
    exact ih

theorem correct (w : Bits) :
    Outcome (code.row w) 0 (lands w) (date w.length) := by
  rw [←runScan]
  exact (initial w).correct (Nat.le_refl _)

theorem eventually (w : Bits) : detector.eventually (code.row w) ↔ lands w=true :=
  outcome (correct w)

def image (as bs : Bits) := run (code.row (as++bs)) (duration as.length)
def whereAt (as bs : Bits) := origin (margin (as++bs).length) bs.length

theorem reached (as bs : Bits) :
    State (image as bs) (margin (as++bs).length) (execute true as) bs :=
  across as (initial (as++bs))

theorem cells (as bs : Bits) (b : Bool) :
    let y := image as (b::bs)
    let j := whereAt as (b::bs)
    y (j-1)=b ∧ y (j+8)=lands as ∧
      run y 9 (j+1)=(!(y (j+8) && y (j-1))) ∧ (Stock.asked y j ↔ lands as=true) := by
  have h := reached as (b::bs)
  rw [←runScan]
  exact ⟨h.ready.literal,signal h.1,h.ready.raw,h.asks⟩

theorem tests (as bs : Bits) (b c : Bool) :
    let y := image as (b::c::bs)
    let j := whereAt as (b::c::bs)
    Stock.asked (run y 9) (j-7) ↔ ¬(Stock.asked y j ∧ y (j-1)=true) :=
  (reached as (b::c::bs)).tests

theorem diagnostic (as bs : Bits) (b : Bool) :
    let y := image as (b::bs)
    let j := whereAt as (b::bs)
    (detector.eventually (Five.Stock.flip y (j-1)) ↔ execute (nand (lands as) (!b)) bs=true) ∧
    (detector.eventually (Five.Stock.flip y (j+8)) ↔ execute (nand (!lands as) b) bs=true) := by
  rw [←runScan]
  exact (reached as (b::bs)).diagnostic (by unfold margin;rw [List.length_append];omega)

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
