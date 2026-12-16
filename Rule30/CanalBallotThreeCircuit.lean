import Rule30.CanalBallotThreeFacts
import Rule30.CanalBallotTrainTag

/-! Three occupancy or payload cells. Their values and their
intervention effects hold for every incoming state. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
open Meter.Thirteen
set_option Elab.async false

def One (x : Row) (p : Bool) := Screen.Seen x 0 74 (firstWidth p+6) (first p)
def TwoAt (x : Row) (p u : Bool) := Screen.Seen x 0 136 (secondWidth p+6) (second p u)
def ThreeAt (x : Row) (p u v : Bool) := Screen.Seen x 0 156 (thirdWidth p+6) (third p u v)

def one (x : Row) (u : Bool) := Gate.switch x 50 u
def two (x : Row) (u v : Bool) := Gate.switch (run (one x u) 62) 26 v
def three (x : Row) (u v w : Bool) := Gate.switch (run (two x u v) 20) 19 w

def path (x : Row) (u v w : Bool) (t : Nat) :=
  if t<62 then run (one x u) t else if t<82 then run (two x u v) (t-62)
  else run (three x u v w) (t-82)

def nine (x : Row) := Cycle.slot (x 26) (x 25) ++ [x 24]
def ten (x : Row) := [!x 19]

variable {x : Row} {p u v w : Bool} {i j t z f : Nat}

theorem setup (h : Screen.Seen x 0 t (f+6) z) (j : Nat) (u : Bool) :
    Lower (Gate.switch x (1+↑j) u) 0 t ∧
    (band f z j u).holds (Gate.switch x (1+↑j) u) 0 := by
  have r : Screen.Seen (Gate.switch x (1+↑j) u) 0 t (f+6)
      (z ^^^ (u.toNat <<< j)) := by
    cases u
    · simpa [Gate.ordinary] using h
    simpa [Nat.shiftLeft_eq] using Train.edit h j
  have e : (band f z j u).val ((z ^^^ (u.toNat <<< j))>>>f)=
      (z ^^^ (u.toNat <<< j)) := by
    rw [Stage.val,band]
    dsimp only
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_add_div]
  exact ⟨r.1,((z ^^^ (u.toNat <<< j))>>>f),by simp [band],by rw [e];exact r.2⟩

theorem One.secondAt (h : One x p) (u : Bool) :
    Screen.Clear (run (one x u)) 0 62 0 ∧ TwoAt (run (one x u) 62) p u := by
  obtain ⟨r,g⟩ := setup h 49 u
  exact Screen.transmit (Screen.ordinary (one x u) 0 _ _) r g (front p u)

theorem One.thirdAt (h : One x p) (u v : Bool) :
    Screen.Clear (run (two x u v)) 0 20 0 ∧ ThreeAt (run (two x u v) 20) p u v := by
  obtain ⟨r,g⟩ := setup (h.secondAt u).2 25 v
  exact Screen.transmit (Screen.ordinary (two x u v) 0 _ _) r g (relay p u v)

theorem One.firstRead (h : One x p) (u : Bool) :
    one x u 50=(p ^^ u) ∧ Gate.Tag.eighth (one x u) 0=
      if p ^^ u then Cycle.pair else Cycle.solo := by
  have a : x 50=p := by
    rw [show (50:Int)=0+1+↑(49:Nat) by decide,←h.2 49 (by cases p <;> decide)]
    cases p <;> decide
  have b : x 49=false := by
    rw [show (49:Int)=0+1+↑(48:Nat) by decide,←h.2 48 (by cases p <;> decide)]
    cases p <;> decide
  have c : x 47=true := by
    rw [show (47:Int)=0+1+↑(46:Nat) by decide,←h.2 46 (by cases p <;> decide)]
    cases p <;> decide
  simp [Gate.Tag.eighth,one,Gate.switch,a,b,c]
  cases p <;> cases u <;> rfl

theorem TwoAt.secondRead (h : TwoAt x p u) (v : Bool) :
    Gate.switch x 26 v 26=(!((p ^^ u) ^^ v)) ∧
    nine (Gate.switch x 26 v)=if (p ^^ u) ^^ v then Cycle.solo else Cycle.pair := by
  have a : x 26=(!(p ^^ u)) := by
    rw [show (26:Int)=0+1+↑(25:Nat) by decide,←h.2 25 (by cases p <;> decide)]
    cases p <;> cases u <;> decide
  have b : x 25=false := by
    rw [show (25:Int)=0+1+↑(24:Nat) by decide,←h.2 24 (by cases p <;> decide)]
    cases p <;> cases u <;> decide
  have c : x 24=true := by
    rw [show (24:Int)=0+1+↑(23:Nat) by decide,←h.2 23 (by cases p <;> decide)]
    cases p <;> cases u <;> decide
  simp [nine,Gate.switch,a,b,c]
  cases p <;> cases u <;> cases v <;> rfl

theorem ThreeAt.thirdRead (h : ThreeAt x p u v) (w : Bool) :
    Gate.switch x 19 w 19=answer p u v w ∧ ten (Gate.switch x 19 w)=[!answer p u v w] := by
  have a : x 19=((p ^^ u) ^^ v) := by
    rw [show (19:Int)=0+1+↑(18:Nat) by decide,←h.2 18 (by cases p <;> decide)]
    cases p <;> cases u <;> cases v <;> decide
  simp [Gate.switch,a,ten,answer]

theorem One.probes (h : One x p) (u v w : Bool) :
    path x u v w 0 50=(p ^^ u) ∧ path x u v w 62 26=(!((p ^^ u) ^^ v)) ∧
    path x u v w 82 19=answer p u v w :=
  ⟨(h.firstRead u).1,((h.secondAt u).2.secondRead v).1,((h.thirdAt u v).2.thirdRead w).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
