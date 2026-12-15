import Rule30.TwoReachFirstFlow

/-!
A single physical command switches the answer polarity at any chosen
stage and every later stage. This also covers edits made before the
first successful candidate. The observer continues sampling the same
sites on the original schedule.
-/
namespace Rule30.Two.Reach.First.Flow
open Barrington (Pin Script Cycle runPins)
open Feedback.Five
open Feedback.Five.Serial (words)
variable {α : Type} {f : Stages α} {v : α → Bool} {a : Nat → Bool}

def before (f : Stages α) : Nat → Script α
  | 0 => f 0++[.high]
  | k+1 => series f k++f (k+1)++[.high]

theorem split (f : Stages α) (k : Nat) : series f k=before f k++[.high] := by
  cases k <;> simp [series,before,mark,List.append_assoc]

def atPin (f : Stages α) (k : Nat) := (before f k).length
def onset (f : Stages α) (k : Nat) := 39*atPin f k
def contact (f : Stages α) (k : Nat) := Dense.wire (atPin f k)
def invert (f : Stages α) (v : α → Bool) (k : Nat) :=
  Recurrent.toggle (run (row f v) (onset f k)) (contact f k)

theorem lead (f : Stages α) (k : Nat) : onset f k+39=tick f k := by
  rw [tick,onset,atPin,count,split,List.length_append,List.length_singleton]
  omega

theorem contact_high (f : Stages α) (v : α → Bool) (k : Nat) :
    run (row f v) (onset f k) (contact f k)=true := by
  have e : atPin f k<count f k := by
    rw [atPin,count,split,List.length_append,List.length_singleton];omega
  rw [onset,contact,launch,stable f e,split,atPin,List.getElem?_append_right (Nat.le_refl _)]
  simp [Barrington.read]

private def mode (b : Bool) : State := if b then 2 else 0

private theorem swapped (s : State) : act true (act true s)=s := by decide +revert +kernel

private theorem altered (u : answers f v a) (k : Nat) :
    runPins v (before f k++[.low]) 4=runPins v (series f k) (mode (a k)) := by
  have e := u k 4
  rw [split,Barrington.join] at e
  change act true (runPins v (before f k) 4)=Cycle.a.effect (a k) 4 at e
  have w := congrArg (act true) e
  rw [swapped] at w
  rw [u k,Barrington.join,w]
  cases a k <;> rfl

private theorem next_value (u : answers f v a) {k h : Nat} {z : Script α}
    (e : series f h=series f k++z) :
    runPins v (before f k++.low::z) 4 = Cycle.a.effect (a h) (mode (a k)) := by
  rw [show before f k++.low::z=(before f k++[.low])++z by simp,
    Barrington.join,altered u,← Barrington.join,← e,u h]

theorem switched (u : answers f v a) {k h : Nat} (l : k≤h) :
    run (invert f v k) (tick f h-onset f k) (site f h)=a h := by
  obtain ⟨z,e⟩ := later f l
  let x := (before f k).map (Barrington.read v)
  let y := z.map (Barrington.read v)
  have sz : count f h=x.length+1+y.length := by
    rw [count,e,split,List.length_append,List.length_append,List.length_singleton]
    simp [x,y]
  have eq : words (feed f v) (x.length+1+y.length)=x++true::y := by
    rw [← sz,aligned,e,split,List.map_append,List.map_append,List.append_assoc]
    rfl
  have g := Dense.changed (feed f v) 4 x y true eq 5 (by decide)
  have r : eval (x++(!true)::y) 4=Cycle.a.effect (a h) (mode (a k)) := by
    have t := next_value u e
    rw [runPins,List.map_append,List.map_cons] at t
    exact t
  have b (d e : Bool) : (packet (Cycle.a.effect d (mode e))).testBit 5=d := by
    cases d <;> cases e <;> rfl
  have len : x.length=atPin f k := by simp [x,atPin]
  rw [r,b,← sz,len,show 39*(1+y.length)=tick f h-onset f k by unfold tick onset;omega] at g
  exact g

theorem persistent_flip (u : answers f v a) {k h : Nat} (l : k≤h) :
    run (invert f v k) (tick f h-onset f k) (site f h)=(!run (row f v) (tick f h) (site f h)) := by
  rw [switched u l,sample u,Bool.not_not]

end Rule30.Two.Reach.First.Flow
