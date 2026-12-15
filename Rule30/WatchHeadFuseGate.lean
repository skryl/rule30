import Rule30.WatchHeadFusePort

/-!
At the same fixed laboratory sites, a new gate result at site −13
supplies an entire nine-site output thirteen ticks later. The
conditional replacement is a diagnostic. The unedited result
is recovered by putting back the value the gate actually wrote.
-/
namespace Rule30.HeadFuse
open Packet Ruler Plan.Packed
open Quad.Glider (after)

def put (x : Row) (b : Bool) : Row := fun j => if j= -13 then b else x j
def set (z : Nat) (b : Bool) := if z.testBit 6=b then z else z ^^^ 64
def low (a : Pair) := evolve (seed a) 2 >>> 202
def visit (p : Track) (n t : Nat) := run (row p) (240*n+t)

theorem unchanged (x : Row) : put x (x (-13))=x := by
  funext j
  rw [put];split
  · subst j;rfl
  rfl

theorem replaced (x : Row) (z : Nat) (a : Has x (-19) 35 z) (b : Bool) :
    Has (put x b) (-19) 35 (set z b) := by
  intro i l
  by_cases h : i=6
  · subst i
    rw [put,if_pos (by decide),set]
    split
    · assumption
    rename_i n
    rw [Nat.testBit_xor,show (64:Nat).testBit 6=true by decide]
    exact (show ∀ u v : Bool,u≠v → (u ^^ true)=v by decide) _ _ n
  rw [put,if_neg (by omega),set]
  split
  · exact a _ l
  rw [Nat.testBit_xor,show 64=2^6 by decide,Nat.testBit_two_pow,
    decide_eq_false (Ne.symm h),Bool.xor_false]
  exact a _ l

theorem releaseCheck (a : Pair) (b : Bool) :
    agree 9 (evolve (set (low a) b) 13) (report a.u b)=true := by
  cases a;decide +revert +kernel

theorem raw (p : Track) (n : Nat) (h : Ready p n) :
    Has (visit p n 2) (-19) 35 (low (p n)) := by
  intro k a
  have r := after (cone p n) 2 (m:=240) (by decide)
  rw [low,Nat.testBit_shiftRight,r _ (by omega),
    ←station _ _ h 2 _ (by unfold ray base;omega),frame,visit,
    show base n+↑(202+k:Nat)+↑(240*n+2:Nat)= -19+↑k by unfold base;omega]

theorem diagnostic (p : Track) (n : Nat) (h : Ready p n) (b : Bool) :
    Has (run (put (visit p n 2) b) 13) (-6) 9 (report (p n).u b) :=
  ((replaced _ _ (raw p n h) b).after 13 (m:=9) (by decide)).replace (Nat.le_refl _)
    (releaseCheck _ _)

theorem laboratory (p : Track) (n : Nat) (h : Ready p n) (t : Nat) (r : Int) (a : -21≤r) :
    visit p n t (r+↑t)=frame (row p) t (r-240*↑n) := by
  rw [visit,←station _ _ h t _ (by unfold ray;omega),frame,
    show r-240*↑n+↑(240*n+t:Nat)=r+↑t by omega]

theorem rawCheck (a : Pair) :
    (tile a).testBit 211=(!a.d) ∧ (tile a).testBit 212=false := by
  cases a;decide +revert +kernel

theorem input (p : Track) (n : Nat) (h : Ready p n) :
    let x := visit p n 0
    x (-15)=true ∧ x (-14)=(p n).u ∧ x (-13)=true ∧ x (-12)=(!(p n).d) ∧ x (-11)=false := by
  have e (i : Nat) (l : i≤4) :
      visit p n 0 (-15+↑i)=(tile (p n)).testBit (208+i) := by
    rw [show (-15:Int)+↑i= -15+↑i+↑(0:Nat) by omega,
      laboratory _ _ h _ _ (by omega),origin,has _ _ _ (by omega)]
    congr 1
    unfold base;omega
  have a := initial (p n)
  have g := rawCheck (p n)
  exact ⟨(e 0 (by decide)).trans a.2.1,(e 1 (by decide)).trans a.2.2.1,
    (e 2 (by decide)).trans a.2.2.2,(e 3 (by decide)).trans g.1,
    (e 4 (by decide)).trans g.2⟩

theorem generated (p : Track) (n : Nat) (h : Ready p n) :
    let x := visit p n 1
    x (-14)=false ∧ x (-13)=(!(p n).u) ∧ x (-12)=(p n).d := by
  have e := reads p n
  have f (i : Int) (l : 0≤i) :
      visit p n 1 (-14+i)=frame (row p) 1 (ray n+i) := by
    rw [show (-14:Int)+i= -15+i+↑(1:Nat) by omega,laboratory _ _ h _ _ (by omega),
      show -15+i-240*↑n=ray n+i by unfold ray;omega]
  exact ⟨(f 0 (by decide)).trans (by simpa using e.1),
    (f 1 (by decide)).trans e.2.1,(f 2 (by decide)).trans e.2.2⟩

theorem written (p : Track) (n : Nat) (h : Ready p n) :
    visit p n 2 (-13)=((!(p n).u) || (p n).d) :=
  (laboratory p n h 2 (-15) (by decide)).trans (gate p n)

theorem passage (p : Track) (n : Nat) (h : Ready p n) :
    Has (visit p n 15) (-6) 9 (report (p n).u (visit p n 2 (-13))) := by
  have e := diagnostic p n h (visit p n 2 (-13))
  rw [unchanged,visit,←run_add,show 240*n+2+13=240*n+15 by omega] at e
  exact e

end Rule30.HeadFuse
