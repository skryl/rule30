import Rule30.CyclicScanHornEncoreLand

/-! The two phase states differ on exactly one site at each emission from 0100. The following tick gives the positive word on four raw sites. -/
namespace Rule30.CyclicScan.Horn.Encore
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Refeed
set_option Elab.async false

open HiddenTile.Ivy.Bud (Stored)

def turnAt (p q r : Nat) := late p q+2*r
def time (p q r : Nat) := tick (turnAt p q r)+2*period
def Pin (x : Row) (p q r : Nat) (a : Bool) :=
  Stored x (supply (feed p q) (4*turnAt p q r+2)) 10 (box (!a))

variable {x : Row} {p q r : Nat} {a : Bool}

theorem loop (p q r : Nat) : feed p q (4*turnAt p q r+1)=opcode 1 := by
  have t := dates p q
  have e : stage p q (turnAt p q r)=.loop := by
    rw [stage,turnAt,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
  rw [lookup _ _ _ _ (by decide),e]
  rfl

theorem contact (g : Aligned x (feed p q) (4*turnAt p q r) (final a false)) :
    Pin (run x (2*period)) p q r a := by
  have d := g.next.ready
  rw [probe,loop] at d
  rw [Nat.two_mul,run_add]
  exact transfer d

theorem Pin.aligned (g : Pin x p q r a) :
    Aligned x (feed p q) (4*turnAt p q r+2) (portPhase (!a)) := by
  cases a
  · exact ⟨g.base,g.word.replace (by decide) (by decide)⟩
  exact g

theorem Pin.read (g : Pin x p q r a) : x 7=(!a) :=
  (g.word 7 (by decide)).symm.trans (by cases a <;> decide)

theorem Pin.update (g : Pin x p q r a) (v : Bool) : Pin (put x (!v)) p q r v := by
  constructor
  · intro i hi
    rw [put,if_neg (by omega),g.base _ hi]
  intro i hi
  have h : ∀u v : Bool,∀k : Fin 10,(box v).testBit k.val=
      if (0:Int)+↑k.val=7 then v else (box u).testBit k.val := by decide +kernel
  rw [put,h (!a) (!v) ⟨i,hi⟩,g.word i hi]

theorem Pin.same (g : Pin x p q r a) : put x (!a)=x := by
  funext i
  by_cases h : i=7
  · rw [h,(untouched _ _).1,g.read]
  exact (untouched _ _).2 _ h

def cells (x : Row) := [x 8,x 3,x 4,x 5]

theorem Pin.written (g : Pin x p q r a) :
    cells (run x 1)=bits (H a) := by
  have e : ∀i : Nat,i<10 → x i=(box (!a)).testBit i := by
    intro i hi
    simpa only [Int.zero_add] using (g.word i hi).symm
  have u : ∀i : Int,2≤i → i≤9 → x i=(box (!a)).testBit i.toNat := by
    intro i h l
    have z := e i.toNat (by omega)
    rwa [show (i.toNat:Int)=i by omega] at z
  simp only [cells,run,step]
  rw [u (8-1) (by decide) (by decide),u 8 (by decide) (by decide),u (8+1) (by decide) (by decide),
    u (3-1) (by decide) (by decide),u 3 (by decide) (by decide),u (3+1) (by decide) (by decide),
    u (4-1) (by decide) (by decide),u 4 (by decide) (by decide),u (4+1) (by decide) (by decide),
    u (5-1) (by decide) (by decide),u 5 (by decide) (by decide),u (5+1) (by decide) (by decide)]
  cases a <;> decide

end Rule30.CyclicScan.Horn.Encore
