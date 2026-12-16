import Rule30.MovingReelRailTail

/-! A finite encoding with exactly the same two background phases
for every input length. Visit the distant contacts, return their
parity, then continue operating on the bit indefinitely. -/
namespace Rule30.MovingReel

def rangeTime (p : List Bool) := duration (railProgram p)
def rangeRow (p : List Bool) (s : Register) (e : Row) :=
  assign (fun i => if i<0 then arch sumStep (railProgram p) railTail i else e i) 0 s.a s.b s.c

theorem rangeRow.ready (p : List Bool) (s : Register) (e : Row) :
    Arch (rangeRow p s e) railTail sumStep (railProgram p) s := by
  constructor
  · intro i l
    rw [rangeRow,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos l]
  have a := rawHolds (rangeRow p s e)
  simp [rangeRow,assign] at a
  exact a

theorem rangeRow.read (q p : List Bool) (b : Bool) (s : Register) (e : Row) :
    let x := rangeRow (q++b::p) s e
    let t := farTime (railProgram (q++b::p))+10*(railProgram q).length
    let j := atRail (b::p)
    run x t (j-1)=(!b) ∧ ∀i : Fin 3,run x t (j+i.val)=railParity q := by
  have u := Arch.along (p:=b::p) (railProgram q) (rangeRow.ready (q++b::p) s e)
  rw [coming.railProgram] at u
  exact u.raw

theorem rangeRow.stream (p : List Bool) (s : Register) (e : Row) :
    Toggling (run (rangeRow p s e) (rangeTime p)) (railParity p) := by
  have u := (rangeRow.ready p s e).returns
  rw [returning,coming.railProgram] at u
  exact u

theorem rangeRow.exterior (p : List Bool) (s : Register) (e : Row) :
    (∀i≤(-32:Int)-17*↑(rangeTime p),rangeRow p s e i=field 8 i) ∧
      (∀i,2<i → rangeRow p s e i=e i) := by
  constructor
  · apply field.back
    intro i l
    rw [(rangeRow.stream p s e).1 _ (by omega),railTail,if_pos (by omega),field.orbit,field,field,
      show (12-i)%14=(8+5*↑(rangeTime p)-i)%14 by
        unfold rangeTime duration period;omega]
  intro i l
  rw [rangeRow,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem rangeRow.forever (p : List Bool) (s : Register) (e : Row) (k : Nat) :
    let x := rangeRow p s e
    let t := rangeTime p+10*k
    let j : Int := -6*↑k
    run x t (j-1)=false ∧ ∀i : Fin 3,run x t (j+i.val)=(railParity p ^^ decide (k%2=1)) := by
  dsimp only
  rw [run_add]
  exact (rangeRow.stream p s e).literal k

end Rule30.MovingReel
