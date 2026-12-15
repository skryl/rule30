import Rule30.DoubleTapeCascadeInfinite
import Rule30.Simulation

/-! One fixed 17-cell detector. Its first 16 cells identify the zero
stage and its last cell is the live borrow. On a failed test the next
eight ticks install a right-moving boundary which keeps the detector
silent forever, independently of every cell beyond the guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler Gapped
set_option Elab.async false

def detector : Detector :=
  ⟨192,(List.range 17).map ((70418:Nat).testBit ·),by decide⟩

variable {x : Row} {j : Int}

theorem read (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ Fits (frame x t) (192-t) 17 70418 := by
  have length : detector.pattern.length=17 := by decide
  have get (i : Fin detector.pattern.length) :
      detector.pattern.get i=(70418:Nat).testBit i.val := by
    simp [detector]
  constructor
  · intro h i hi
    have a := h ⟨i,by omega⟩
    rw [get] at a
    rw [frame,show (192:Int)-t+i+t=192+i by omega]
    exact a
  intro h i
  rw [get]
  have a := h i.val (by omega)
  rw [frame,show (192:Int)-t+i.val+t=192+i.val by omega] at a
  exact a

private theorem low (i : Fin 16) : (70418:Nat).testBit i.val=(word 0).testBit i.val := by
  decide +revert +kernel

theorem body (h : Fits x j 17 70418) : Fits x j 16 (word 0) :=
  fun i hi => (h i (by omega)).trans (low ⟨i,hi⟩)

theorem trigger (h : Stage x j 0) : Fits x j 17 70418 ↔ x (j+16)=true := by
  constructor
  · exact fun a => (a 16 (by decide)).trans (by decide)
  intro a i hi
  by_cases lt : i<16
  · exact (h.1 i lt).trans (low ⟨i,lt⟩).symm
  rw [show i=16 by omega]
  exact a.trans (by decide)

private theorem delayed (t : Fin 8) (q : Bool) :
    let y := (Band.mk 18 (4882 ||| ((q.toNat+2) <<< 16))).after t.val
    t.val≠0 → ¬∀ i : Fin 8, i.val<y.width →
      y.word.testBit i.val=(70418:Nat).testBit (i.val+t.val) := by
  decide +revert +kernel

theorem intervening (s : Stage x j 0) (t : Nat) (pos : 0<t) (small : t<8) :
    ¬Fits (frame x t) (j-t) 17 70418 := by
  let q := x (j+16)
  have head : Fits x (j+↑(16:Nat)) 2 (q.toNat+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      change q=(q.toNat+2).testBit 0
      cases q <;> decide
    rw [show j+↑(16:Nat)+↑(1:Nat)=j+17 by omega,s.2]
    cases q <;> decide
  have full : (Band.mk 18 (4882 ||| ((q.toNat+2) <<< 16))).Has x j :=
    s.1.join head (by decide)
  intro f
  apply delayed ⟨t,small⟩ q (by dsimp;omega)
  intro i a
  have e := f (i.val+t) (by omega)
  rw [show j-t+↑(i.val+t:Nat)=j+i.val by omega] at e
  exact ((full.run t) _ a).symm.trans e

/-- Finite prefix at the left of any right-moving marker. -/
private theorem seed (s : Lane .right x (0+10*k) (197-9*(k:Nat))) :
    (Band.mk 30 592678302).Has x (172-9*k) := by
  have a (i : Fin 25) :
      bit (65+i.val)=(592678302:Nat).testBit i.val := by decide +revert +kernel
  have b (i : Fin 5) : Form.right.word.testBit i.val=(592678302:Nat).testBit (25+i.val) := by
    decide +revert +kernel
  intro i hi
  change i<30 at hi
  by_cases lt : i<25
  · rw [s.early _ (by omega),stock,bit.same (j:=65+i) (by omega)]
    exact a ⟨i,lt⟩
  rw [show (172:Int)-9*k+i=197-9*k+↑(i-25:Nat) by omega,
    s.2.1.1 _ (by change i-25<5;omega)]
  have e := b ⟨i-25,by omega⟩
  dsimp only at e
  rwa [show 25+(i-25)=i by omega] at e

private theorem near (k r : Fin 10) :
    let y := (Band.mk 30 592678302).after r.val
    ¬∀ i : Fin 7, 20-k.val-r.val+i.val<y.width →
      y.word.testBit (20-k.val-r.val+i.val)=(70418:Nat).testBit i.val := by
  decide +revert +kernel

private theorem far (k : Fin 101) :
    ¬∀ i : Fin 7, bit (k.val+i.val)=(70418:Nat).testBit i.val := by
  decide +revert +kernel

theorem silent (h : Bank x 0) (t : Nat) : ¬detector.fires (run x t) := by
  let k := t/10
  let r := t%10
  have bound : r<10 := by unfold r;omega
  have total : t=10*k+r := by unfold k r;omega
  rw [read]
  intro hit
  by_cases early : k<10
  · apply near ⟨k,early⟩ ⟨r,bound⟩
    intro i a
    have obs := seed (k:=k) (h.right k).1
    have p := (obs.run r) (20-k-r+i.val) a
    rw [←add,←total,show (172:Int)-9*k+↑(20-k-r+i.val:Nat)=192-t+i.val by omega] at p
    exact p.symm.trans (hit i.val (by omega))
  let m := (95+(192-(t:Int))+11*(0+t))%101
  apply far ⟨m.toNat,by unfold m;omega⟩
  intro i
  have q := hit i.val (by omega)
  rw [(h.right (k+1)).2 t (by omega) _ (by omega),stock,
    bit.same (j:=(m.toNat:Int)+i.val) (by unfold m;omega)] at q
  exact q

theorem install (left : ∀ i<200, x i=stock 0 i) (off : x 200=false) (guard : x 201=true) :
    Bank x 0 := by
  apply (Bank.install (x:=stock 0) (a:=0) (fun _ _ => rfl)).copy
  intro i hi
  change i≤200+1 at hi
  by_cases low : i<200
  · rw [left _ low,clear,if_neg (by unfold leftCell;omega)]
  rcases (show i=200 ∨ i=201 by omega) with rfl|rfl
  · exact off
  exact guard.trans (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
