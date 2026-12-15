import Rule30.CompassGrowthCounterCompareControl

/-!
Uniform binary launch. The compiler reads the two mode bits, the
number of units to move and the original machine input. It never
reads a future PC, register or gate value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Pulse (Word)
open Guard (center)
open Clock.Walker (fire)

variable {k : Nat} (p : Program k) (c : State k) (n : Nat) (moveUnits echo : Bool)

def layout :=
  let i := if moveUnits then 2*n else n
  let m := if moveUnits then total c else total c-n
  if echo then shift p c i n else distance p c i n c.pc m

def word : Word := moveUnits::echo::Pulse.pack (Four.Signed.digits n) (input p c)

def select (w : Word) : Word × Nat :=
  let (j,u) := Pulse.parse w.tail.tail
  let n := Watched.pack j
  let d := consult (Watched.pack (Pulse.parse u).1) fun k p =>
    layout p (load k (Table.parse (limit k) u)) n (w.headD false) (w.tail.headD false)
  (u,d)

theorem assembled : select (word p c n moveUnits echo)=(input p c,layout p c n moveUnits echo) := by
  have y : Watched.pack (Pulse.parse (input p c)).1=(tag p c.pc).val := by
    rw [input,Table.input,Pulse.parsed,Tally.digits_eq]
    rfl
  simp only [select,word,List.headD_cons,List.tail_cons,Pulse.parsed,Tally.digits_eq,y]
  rw [used,input,Table.parsed,restored]

def encoding : Encoding :=
  {code with
    start := fun w => code.start (select w).1-↑(select w).2
    data := fun w => code.data (select w).1}

theorem prepared : encoding.row (word p c n moveUnits echo)=
    Guard.seed p c (layout p c n moveUnits echo) := by
  have h (w : Word) :
      encoding.row w=(Guard.translate code (select w).2).row (select w).1 := rfl
  rw [h,assembled];rfl

theorem independent {d : State k} (e : c.pc=d.pc) (h : total c=total d) :
    layout p c n moveUnits echo=layout p d n moveUnits echo := by
  simp only [layout,shift,time,distance,e,h]

theorem equivalent {s : Nat → Clock.Crop}
    (a : Clock.Stream s (encoding.row (word p c n moveUnits echo))) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ r, fire (center s r) (Clock.Walker.track (center s) r)=true := by
  rw [prepared] at a
  exact Guard.equivalent p c _ a

variable (a : Bool) (q : Label k) (x y : Nat)

theorem drain_input :
    let c := point a q (n+x) y
    encoding.row (word p c n false false)=direct p c n n q (x+y) ∧
      encoding.row (word p c n false true)=seed p c n n := by
  dsimp only
  rw [prepared,prepared]
  have h : layout p (point a q (n+x) y) n false false=
      distance p (point a q (n+x) y) n n q (x+y) := by
    simp only [layout,Bool.false_eq_true,if_false,label,sum,show n+x+y-n=x+y by omega]
  rw [h]
  exact ⟨rfl,rfl⟩

theorem transfer_input :
    let c := point a q (n+x) y
    encoding.row (word p c n true false)=direct p c (2*n) n q (x+(y+n)) ∧
      encoding.row (word p c n true true)=seed p c (2*n) n := by
  dsimp only
  rw [prepared,prepared]
  have h : layout p (point a q (n+x) y) n true false=
      distance p (point a q (n+x) y) (2*n) n q (x+(y+n)) := by
    simp only [layout,if_true,Bool.false_eq_true,if_false,label,sum,show n+x+y=x+(y+n) by omega]
  rw [h]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
