import Rule30.CompassBellCrestFoldBelt

/-!
At a late crossing, the one cell immediately east of the detector
is necessary for the report. Repairing that cell to zero restores
the stripe in nineteen ticks and preserves the full clock.
-/
namespace Rule30.HiddenTile.Restart
open Ruler (frame)
open Pace (roll)
open Difference (gate stop)

def reset (x : Row) : Row := fun i => if i= -2 then false else x i

def original : Nat := 2^18*Pace.body Pace.Piece.middle 0+Difference.seed
def restored : Nat := 2^10*(original ^^^ 2^30)+0x155

theorem restoreCheck :
    (∀ u : Fin 19, (roll restored u.val >>> (31-u.val))%2^9≠Difference.mark) ∧
    roll restored 19%2^20=0xaaaaa := by decide +kernel

variable {x y : Row} {k m : Nat} {w : List Bool}

theorem Ready.cross (e : Ready x k w m y) (h : k<w.count true) :
    Strip (run x (stop k w.length)) (-32) 96 original := by
  have b := Pace.join (e.contact (by omega)) (Difference.overshoot e.high h) (by decide)
  intro i hi
  have g := b i hi
  rw [frame,gate,
    show -14-↑(stop k w.length)-↑(18:Nat)+↑i+↑(stop k w.length)= -32+↑i by omega] at g
  exact g

theorem Ready.highBit (e : Ready x k w m y) (h : k<w.count true) :
    run x (stop k w.length) (-2)=true := by
  have a := e.cross h 30 (by decide)
  exact a.trans (by decide +kernel)

theorem Ready.repair (e : Ready x k w m y) (h : k<w.count true) :
    Strip (reset (run x (stop k w.length))) (-32) 96 (original ^^^ 2^30) := by
  intro i hi
  rw [reset,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases q : i=30
  · subst i;rw [if_pos (by decide)];decide +kernel
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false,e.cross h i hi]

theorem Ready.baseBar (e : Ready x k w m y) (h : k<w.count true) :
    Bar (reset (run x (stop k w.length))) 0 (edge m) (-22) := by
  intro i lo hi
  change reset _ i=_
  rw [reset,if_neg (by omega),e.enter (by omega) _ (by omega),mouth,if_neg (by omega),
    Difference.target]
  by_cases p : i%2=0
  · rw [decide_eq_true p,decide_eq_true (by omega)]
  rw [decide_eq_false p,decide_eq_false (by omega)]

theorem Ready.window (e : Ready x k w m y) (h : k<w.count true) (u : Nat) :
    Strip (frame (reset (run x (stop k w.length))) u) (-42) (106-2*u) (roll restored u) := by
  have f : Strip (reset (run x (stop k w.length))) (-32-↑(10:Nat)) 10 0x155 := by
    have t : ∀ i : Fin 10, decide (((-32:Int)-↑(10:Nat)+↑i.val)%2=0) =
        (0x155:Nat).testBit i.val := by decide +kernel
    intro i hi
    exact (e.baseBar h _ (by have := margins m;omega) (by omega)).trans (t ⟨i,hi⟩)
  exact Difference.history (Pace.join f (e.repair h) (by decide)) u

theorem Ready.resting (e : Ready x k w m y) (h : k<w.count true) :
    LongBelt (reset (run x (stop k w.length))) 0 m := by
  refine ⟨e.baseBar h,?_⟩
  intro i lo hi
  by_cases left : i≤ -22
  · exact (e.baseBar h).move (by decide) 19 i lo left
  have a := (e.window h 19).trim (by decide) restoreCheck.2 (i+23).toNat (by omega)
  rw [frame,show (-42:Int)+↑(i+23).toNat+↑(19:Nat)=i by omega] at a
  have g : ∀ n : Fin 20, (0xaaaaa:Nat).testBit n.val=decide (n.val%2=1) := by decide +kernel
  have b := g ⟨(i+23).toNat,by omega⟩
  dsimp only at b
  rw [Nat.zero_add,a,b]
  by_cases p : i%2=0
  · rw [decide_eq_true p,decide_eq_true (by omega)]
  rw [decide_eq_false p,decide_eq_false (by omega)]

theorem Ready.lowBit (e : Ready x k w m y) (h : w.count true=k) :
    run x (stop k w.length) (-2)=false := by
  obtain ⟨i,hi,p⟩ := Difference.exactTime e.high h
  have a := p.trim (Pace.header ⟨i,hi⟩).1 (Pace.header ⟨i,hi⟩).2 12 (by decide)
  rw [frame,gate,show -14-↑(stop k w.length)+↑(12:Nat)+↑(stop k w.length)= -2 by omega] at a
  exact a.trans (by decide)

theorem Ready.restored (e : Ready x k w m y) (h : k<w.count true) :
    Matches (run (reset (run x (stop k w.length))) (gap m)) y m := by
  let z := reset (run x (stop k w.length))
  have l : ∀ i : Int, i<(↑m:Int)-11-↑(gap m) →
      run z 0 i=under (pause m) (↑m-11) (gap m) y i := by
    intro i hi
    have a : i<edge m := hi
    have b := margins m
    change reset _ i=_
    rw [reset,if_neg (by omega),e.enter (by omega) _ (by omega),mouth,if_pos a]
  have u := realized l (fun r hr =>
    ((e.resting h).clock r (by omega)).trim (by decide) rfl)
  rw [Nat.zero_add] at u
  exact u

theorem Ready.silent (e : Ready x k w m y) (h : k<w.count true) (g : Safe y m)
    (t : Nat) (ht : t<gap m) :
    ¬Difference.detector.fires (run (reset (run x (stop k w.length))) t) := by
  by_cases a : t<19
  · rw [Difference.fires]
    intro bad
    have q := Difference.window (e.window h t) (by omega) (by omega) bad
    rw [show ((-11:Int)-↑t- -42).toNat=31-t by omega] at q
    exact restoreCheck.1 ⟨t,a⟩ q
  apply passage (e.resting h) _ g t (by omega) (by omega)
  rw [Nat.zero_add]
  exact e.restored h

end Rule30.HiddenTile.Restart
