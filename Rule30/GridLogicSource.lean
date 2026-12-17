import Rule30.GridLogicChoose

/-!
The first operand has a literal source with a polarity fixed by
the program and the original data. Three fresh tape bits supply
all eight possible inputs to the second operation.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (flip)
open Product (applyGate Mask)

def start (p : Library) (k : Key) (s : Input) := board p 40 k s (fun _ => false)
def bias (p : Library) (k : Key) (s : Input) := source (run (start p k s) 49)

theorem digit (p : Library) (k : Key) (s : Input) (w : Digits) (i : Nat) :
    let j := -↑(50+i:Nat)
    board p 40 k s w j=(Wire.Beat.clock 0 j ^^ w i) := by
  have e := Product.literal 0 (packet s) (tape p 40 k s w) (41+i)
  dsimp only at e
  rw [show Wire.Stream.beginTime 0=9 from rfl,←Nat.add_assoc,
    show tape p 40 k s w (41+i)=w i by
      simp [tape,show ¬41+i=0 by omega,show ¬41+i≤40 by omega,show 41+i-40-1=i by omega]] at e
  exact e

theorem supply (p : Library) (k : Key) (s : Input) (w : Digits) :
    let x := board p 40 k s w
    source (run x 49)=(bias p k s ^^ w 0) := by
  let z : Digits := fun _ => false
  have e : Product.Same (tape p 40 k s w) (tape p 40 k s z) 41 := by
    intro i l
    simp only [tape,if_pos (show i≤40 by omega)]
  have d : ∀ i> -50,board p 40 k s w i=start p k s i :=
    Product.initial_prefix 0 (packet s) e
  have f := DelayWord.Ladder.toggle d 49
  have a : board p 40 k s w (-50)=w 0 := (digit p k s w 0).trans (Bool.false_xor _)
  have b : start p k s (-50)=false := (digit p k s z 0).trans (Bool.false_xor _)
  rw [Ruler.frame,Ruler.frame,show -50+↑(49:Nat)=(-1:Int) by decide,
    a,b,Bool.xor_false] at f
  have g : run (board p 40 k s w) 49 0=run (start p k s) 49 0 :=
    light_cone (fun i l _ => d i (by omega))
  dsimp only [bias,source]
  rw [f,g]
  exact (show ∀ a b c : Bool,(a ^^ b ^^ !c)=(b ^^ !c ^^ a) by decide) _ _ _

theorem inputs {p : Library} (h : ∀ s,ActiveCheck p s) (k : Key) (s : Input) :
    ∃ m : Mask,∀ w : Digits,
      let x := board p 40 k s w
      let y := run x 49
      let z := run x 51
      y 1=value k s ∧ twoLink y ∧ z 1=(y 1 ^^ bias p k s ^^ w 0) ∧
        twoLink z ∧ run x 53 1=applyGate m (z 1) (w 1) (w 2) := by
  obtain ⟨m,g⟩ := operation p k s
  refine ⟨m,fun w => ?_⟩
  obtain ⟨a,b,c,d,_⟩ := successive h k s w
  rw [supply,←Bool.xor_assoc] at c
  exact ⟨a,b,c,d,g w⟩

theorem all_triples {p : Library} (h : ∀ s,ActiveCheck p s)
    (k : Key) (s : Input) (w : Digits) (a b c : Bool) :
    ∃ v : Digits,run (board p 40 k s v) 51 1=a ∧ v 1=b ∧ v 2=c ∧
      ∀ i,v (3+i)=w i := by
  let v : Digits := fun i =>
    if i=0 then value k s ^^ bias p k s ^^ a
    else if i=1 then b else if i=2 then c else w (i-3)
  obtain ⟨_,q⟩ := inputs h k s
  obtain ⟨e,_,g,_,_⟩ := q v
  refine ⟨v,?_,rfl,rfl,fun i => ?_⟩
  · rw [g,e,show v 0=(value k s ^^ bias p k s ^^ a) from rfl]
    exact (show ∀ x y : Bool,(x ^^ (x ^^ y))=y by decide) _ _
  simp [v,show 3+i≠0 by omega,show 3+i≠1 by omega,show 3+i≠2 by omega,
    show 3+i-3=i by omega]

end Rule30.Grid.Logic
