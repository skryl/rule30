import Rule30.CompassBellApertureSevenSoundPortRivetPin

/-! This fixed 64-site word turns a completely exposed bit into
one of two forced eastern prefixes. The inverse fit places a
phase-six Canal field on the western side at the same time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin

def word : Nat := 0x13010637d00b11cd
def seed (r : Bool) := word+2^64*r.toNat
def width (r : Bool) := if r then 21 else 18
def code (r : Bool) := if r then 0xaf366 else 0x105ac
def topRow (b : Int) : Row := fun i=>word.testBit (i-(b-30)).toNat
def panel (b : Int) := Latch.fit (topRow b) 32 (b+1) (lay b 6 0)
def Ready (x : Row) (b : Int) := ∀i<b+34,x i=panel b i
def Contact (x : Row) (b : Int) (r : Bool) :=
  Lower x b 6 ∧ Has x (b+1) (width r) (code r)

variable {x y : Row} {b : Int} {r : Bool} {t : Nat}

theorem panelBits (b : Int) : Has (panel b) (b-30) 64 word := by
  intro i _
  have a := (Latch.fitted (topRow b) 32 (b+1) (lay b 6 0)).2 0 (by decide)
    (b-30+↑i) (by omega)
  change panel b (b-30+↑i)=topRow b (b-30+↑i) at a
  rw [a,topRow,show (b-30+↑i-(b-30)).toNat=i by omega]

theorem panelClock (b : Int) : ∀i≤b+1,run (panel b) 32 i=lay b 6 0 i := by
  intro i l
  have q := congrFun (Latch.fitted (topRow b) 32 (b+1) (lay b 6 0)).1 i
  exact q.trans (if_pos l)

theorem west (h : ∀i<b,x i=y i) (t : Nat) (i : Int) (l : i+↑t<b) :
    run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Ready.clock (h : Ready x b) :
    Lower (run x 32) b 6 ∧ run x 32 (b+1)=false := by
  constructor
  · intro i
    rw [west h _ _ (by omega),panelClock _ _ (by omega),lower]
  rw [west h _ _ (by omega),panelClock _ _ (by omega),Canal.top]
  rfl

theorem Ready.pack (h : Ready x b) : Has x (b-30) 65 (seed (x (b+34))) := by
  intro i l
  have a : ∀r : Bool,∀j : Fin 65,
      (seed r).testBit j.val=if j.val=64 then r else word.testBit j.val := by decide +kernel
  rw [show (seed (x (b+34))).testBit i=_ from a _ ⟨i,l⟩]
  by_cases v : i=64
  · rw [if_pos v,show b-30+↑i=b+34 by omega]
  rw [if_neg v,panelBits b i (by omega),h (b-30+↑i) (by omega)]

set_option maxRecDepth 3200 in
theorem table : ∀r : Bool,∀i : Fin 20,1+i.val<width r →
    let a:=follow (seed r) (2^65-1) 32
    a.2.testBit i.val=true ∧ (code r).testBit (1+i.val)=a.1.testBit i.val := by
  decide +kernel

theorem Ready.contact (h : Ready x b) : Contact (run x 32) b (x (b+34)) := by
  have a := (HasKnown h.pack).advance 32
  refine ⟨h.clock.1,fun i l=>?_⟩
  cases i with
  | zero =>
    have z : ∀r : Bool,(code r).testBit 0=false := by decide +kernel
    rw [z,Int.natCast_zero,Int.add_zero,h.clock.2]
  | succ i =>
    have v : width (x (b+34))≤21 := by unfold width;split <;> decide
    obtain ⟨g,k⟩ := table (x (b+34)) ⟨i,by omega⟩ (by dsimp;omega)
    dsimp only at g k
    rw [show i+1=1+i by omega,k,a i g]
    congr 1;omega

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
