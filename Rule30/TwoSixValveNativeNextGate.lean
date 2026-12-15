import Rule30.TwoSixValveNativeNextSource
import Rule30.TwoSixValveNativeNextTable
import Rule30.TwoSixValveNativeFixture

/-!
After the first physical decision, sample two more cells on
the same unmodified orbit. The word 01 selects a second DECY.
The first cell controls that word under a single-site edit.
-/
namespace Rule30.Two.Six.Valve.Native.Next
open Packet (evolve)
open Ruler (frame)
open Track (Machine)

def fixture (c : Case) : Fixture 13 :=
  ⟨key c,index,start c,word c,date c,length c,packed c,rightmost c,period c,used c,observed c⟩

/-- The two inputs arrive 126 and 166 ticks after the first command. -/
def readLater (z : Row) := (!frame z 126 (-12)) && frame z 166 (-14)
def dec1 (z : Row) := frame z 27 (-8)
def dec2 (z : Row) := readLater (frame z 27)

private def modified (c : Case) (b : Bool) :=
  let w := evolve (word c) 27
  if w.testBit 7=b then w else w ^^^ 128

set_option maxRecDepth 3000 in
private theorem circuit (c : Case) (b : Bool) :
    (evolve (word c) 27).testBit 7=decide (residue c%3=0) ∧
    ((!((evolve (modified c b) 126).testBit 3)) && (evolve (modified c b) 166).testBit 1)
      =(b && decide (residue c%9=0)) := by decide +revert +kernel

variable {c : Case} {z : Row} {x y : Nat} {u : Machine 0}

private theorem forced (h : Suffix z (-15) (word c)) (b : Bool) :
    Suffix (Priority.edit z b) (-15) (modified c b) := by
  intro i
  by_cases u : i=7
  · subst i
    rw [Priority.edit,force,if_pos (by decide)]
    dsimp only [modified]
    split
    · assumption
    rename_i y
    rw [Nat.testBit_xor,show (128:Nat).testBit 7=true by decide]
    exact (show ∀ x y : Bool, x≠y → (x ^^ true)=y by decide) _ _ y
  rw [Priority.edit,force,if_neg (by omega),←h.after]
  dsimp only [modified]
  split
  · rfl
  have v : (128:Nat).testBit i=false := by
    by_cases l : i<7
    · have y : ∀ j : Fin 7, (128:Nat).testBit j.val=false := by decide
      exact y ⟨i,l⟩
    exact Nat.testBit_lt_two_pow (Nat.pow_lt_pow_of_lt (show 1<2 by decide) (show 7<i by omega))
  rw [Nat.testBit_xor,v,Bool.xor_false]

structure Signals (z : Row) (y : Nat) : Prop where
  first : dec1 z=decide (0<y)
  second : dec2 z=decide (1<y)
  gate : ∀ b, readLater (Priority.edit z b)=(b && decide (1<y))

theorem signals (r : Prime.pack x y%36=residue c) (h : Suffix z (-15) (word c)) :
    Signals z y := by
  obtain ⟨u,v⟩ := counters r
  have a : dec1 z=decide (0<y) :=
    (((h.after 27) 7).symm.trans (circuit c true).1).trans (decide_eq_decide.mpr u)
  have g (b : Bool) : readLater (Priority.edit z b)=(b && decide (1<y)) := by
    have p := forced h b
    have j : (evolve (modified c b) 126).testBit 3=frame (Priority.edit z b) 126 (-12) :=
      p.after 126 3
    have k : (evolve (modified c b) 166).testBit 1=frame (Priority.edit z b) 166 (-14) :=
      p.after 166 1
    rw [readLater,←j,←k,(circuit c b).2,decide_eq_decide.mpr v]
  refine ⟨a,?_,g⟩
  have f : Priority.edit z (dec1 z)=frame z 27 := by
    funext j
    unfold Priority.edit dec1 force
    split
    · subst j;rfl
    rfl
  rw [dec2,←f,g,a]
  apply Bool.eq_iff_iff.mpr
  simp;omega

theorem loaded (r : Track.Reach (board x y) program (state x y) 0 u) :
    Signals (frame (board x y).row u.port.now) y := by
  obtain ⟨c,g⟩ := cases_exist x y
  apply signals g
  have p : Track.Prime (board x y) (payload x y) (Finite.initial (state x y)) u := by
    cases r with
    | initial t => exact t
  have h := (fixture c).loaded (encodes g) p
  rw [Loader.west,(fixture c).length] at h
  exact h

theorem locations (r : Row) (t : Nat) :
    dec1 (frame r t)=run r (t+27) (↑t+19) ∧
    dec2 (frame r t)=((!run r (t+153) (↑t+141)) && run r (t+193) (↑t+179)) := by
  unfold dec1 dec2 readLater
  rw [←Ruler.add,←Ruler.add,←Ruler.add,frame,frame,frame]
  rw [show -8+↑(t+27:Nat)=(t:Int)+19 by omega,
    show -12+↑(t+27+126:Nat)=(t:Int)+141 by omega,
    show -14+↑(t+27+166:Nat)=(t:Int)+179 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.Two.Six.Valve.Native.Next
