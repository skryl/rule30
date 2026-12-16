import Rule30.CopperDartPlan

/-! The same literal program header appears from initialization onward on the
moving strobe. Odd stride factors keep all dyadic ranks unchanged. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
variable (sync : Bool) (n : Nat) (a b : Bool)

theorem strict : 0<header sync n a b := by
  have z := below (count n)
  have h := enough sync n b
  let g := (layout sync n b).g a
  have x : 0<east g := by unfold east;split <;> decide
  have y : address sync n a b=0-(port g-41*↑(links sync n)) := rfl
  rw [header,y,port];omega

theorem finite : Edge.Finite (seed sync n a b) :=
  ⟨_,(layout sync n b).support a b⟩

theorem crown : Top (frame (seed sync n a b) (tick sync n b)) (header sync n a b) Flag.raw := by
  intro j
  have z := below (count n)
  let p := layout sync n b
  let i := header sync n a b+↑j+↑(tick sync n b)
  have l : 0<p.base a+i := by
    unfold i header
    change 0<p.base a+(p.upper a+12-edge (count n)-↑(tick sync n b)+↑j+↑(tick sync n b))
    unfold Socket.upper;omega
  change run (p.seed a b) p.time i=_
  rw [p.installed,Socket.board,Copper.place,same _ _ _ _ (by omega),lane,if_pos l]
  change Flag.anchor (edge (count n)+(p.base a+i))=_
  rw [show edge (count n)+(p.base a+i)=12+↑j by
    unfold i header
    change edge (count n)+(p.base a+(p.upper a+12-edge (count n)-↑(tick sync n b)+↑j+↑(tick sync n b)))=_
    unfold Socket.upper;omega,Flag.crown]

theorem literal : Top (seed sync n a b) (header sync n a b) Flag.raw := by
  let x := seed sync n a b
  let t := tick sync n b
  let d := header sync n a b
  have h : Returns (frame x t) d 128 := Flag.topReturn (crown sync n a b)
  have u : Returns (frame x t) d t := by
    have w : 128∣t := by unfold t tick stride;rw [Nat.mul_assoc];exact Nat.dvd_mul_right ..
    obtain ⟨j,g⟩ := w
    intro i l
    have v := h.repeatAt j 0 i l
    rw [Nat.add_zero,Ruler.origin,←g] at v
    exact v
  have e := finite sync n a b
  have w := Edge.previous (e.frame t) e u
  intro j
  rw [←w _ (by unfold d;omega)]
  exact crown sync n a b j

def unit : Clock where
  x := seed sync n a b
  d := header sync n a b
  P := 128
  E := age 0 (input n a b)
  B j := Copper.locate (seed sync n a b) (header sync n a b) 0 (128*2^j)
  H := Flag.topReturn (literal sync n a b)
  L j := Copper.found ((layout sync n b).source a b) (Int.le_of_lt (strict ..)) (Flag.dyad j)

def sender : Clock where
  x := seed sync n a b
  d := header sync n a b
  P := stride sync n b
  E := age 0 (input n a b)
  B := (unit sync n a b).distance
  H i l := by
    have h : Returns (seed sync n a b) (header sync n a b) 128 :=
      Flag.topReturn (literal sync n a b)
    have t := h.repeatAt (5*factor sync n b) 0 i l
    rwa [Nat.add_zero,Ruler.origin] at t
  L j := by
    rw [stride,Nat.mul_comm 128,Nat.mul_assoc]
    exact (Fuse.oddChange ((unit sync n a b).change j) (odd sync n b)).1

theorem table : Queue.Binary.Loaded (sender sync n a b) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show (Queue.Fast.raw program).length=18 by decide]
  have r : (List.ofFn fun i : Fin 18 => Flag.raw.testBit i.val)=Queue.Fast.raw program := by decide
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  exact literal sync n a b i.val

end Rule30.Copper.Dart
