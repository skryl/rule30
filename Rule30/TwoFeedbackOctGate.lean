import Rule30.TwoFeedbackGuard

/-!
An eight-level register with a high part carried by a unary tape.
The full Y-zero flag at tick 104 enters the next stored most
significant bit. A one-site edit is effective while the high track
is positive and on levels 0 through 4 after it runs out. The other
three levels ignore it. Both trajectories always return legally.
-/
namespace Rule30.Two.Feedback.Oct
open Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op Stride

abbrev Level := Fin 8
abbrev Case := Fin 10

def phase (l : Level) : Phase := [1,6,3,0,5,2,7,4][l.val]!
def low (l : Level) := decide (l.val%2=1)
def middle (l : Level) := decide (l.val/2%2=1)
def high (l : Level) := decide (4≤l.val)
def flipped (l : Level) := l+4

def empty (c : Case) := decide (2≤c.val)
def level (c : Case) : Level := [0,4,0,1,2,3,4,5,6,7][c.val]!
def flag (c : Case) := decide (c.val=2)
def enabled (c : Case) := decide (c.val≤6)

def written (c : Case) (e : Bool) : Level :=
  let b := if empty c then level c+7 else level c
  if e && enabled c then flipped b else b

def cmd (q : Instruction) : Op :=
  if q.2 then if q.1 then command else ⟨13,19,294992,11⟩
  else if q.1 then ⟨13,19,64618,11⟩ else ⟨13,19,6801,10⟩

theorem cmd_safe (q : Instruction) : (cmd q).Safe := by
  rcases q with ⟨u,v⟩
  cases u <;> cases v
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  exact safe

theorem cmd_width (q : Instruction) : (cmd q).width=19 := by
  rcases q with ⟨u,v⟩;decide +revert

theorem cmd_ticks (q : Instruction) : (cmd q).ticks=13 := by
  rcases q with ⟨u,v⟩;decide +revert

def slot (q : Instruction) (y : Row) := (cmd q).load (Line.clock 42 y)

def Initial (x y : Row) (c : Case) := At x (slot (empty c,true) y) (phase (level c))

def branch (x : Row) (e : Bool) :=
  if e then toggle (run x 104) 24 else run x 104

def resume (x : Row) : Row := fun i => run x 455 (i-258)

theorem ordinary (x : Row) : resume (branch x false)=frame x 43 := by
  funext i
  rw [resume,branch,if_neg (by decide),← run_add]
  rfl

theorem single (x : Row) (i : Int) : branch x true i≠branch x false i ↔ i=24 :=
  toggle_one _ _ _

def beginWord (q : Instruction) (l : Level) := join 1 19 (cmd q).bits (word (phase l))
def one (q : Instruction) (l : Level) := evolve (beginWord q l) 13

def size (l : Level) := [103,105,105,104,102,103,102,102][l.val]!
private def firstSteps (l : Level) := Stride.parse
  ["33133","13333","13333","13333","33331","13333","31333","13333"][l.val]!

private def wide (c : Case) := join 1 798 (prior 42) (one (empty c,true) (level c))
private def mid (c : Case) := evolve (wide c) 91
private def altered (c : Case) (e : Bool) :=
  if e then mid c ^^^ (1 <<< 737) else mid c
private def width (c : Case) := [771, 769, 775, 770, 773, 774, 771, 775, 773, 770][c.val]!
private def middleSteps (c : Case) := Stride.parse [
    "1333333333333333333333333333333",
    "3333333333333333333133333333333",
    "133333333333131333333333333331333",
    "113333333333333313133333333333333",
    "11333113333333333333333333313313331",
    "333333131333333331313333333333333",
    "333333333333333333313133333333131",
    "333333313133333333333333333333113",
    "133333333331313333333313333333333",
    "333313333333333333333333131133333"][c.val]!
private def finishSteps (c : Case) (e : Bool) := Stride.parse [
    "333133333333333133333333333333333113313333333333333333333333333333333333133333333333313333313333333333331333333333333331333333333133333333333333333333333333333",
    "333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333133331333333333333333333333333333333333333",
    "311333333333331333333333333333333333333333333333333333333333311333333333333113331333333333333333333333333333133133333333333333331333333333333333333333333333333",
    "311333333333333333333331133333333333333313333333333333333333333333333333133333333333313333313333333333331333333333333331333333333133333333333333333333333333333",
    "13131331333313313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333331333333333313",
    "13131331333333333313333133333333333333333333333333333333333331333333331333333333333333333333133333331333333333333333333333311333333333333333331333333333333333331",
    "113333333333333331331333313313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333333333333333333333333331333333333333",
    "1333333333333333333333133333333331133331313333333333333333333333333333333333133333333333333333333333333333333333333333333333313333333333333333333333333333333",
    "3331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333333333333333333331",
    "11333333333333333333333333333333333313333313133311333333333331133333333333133333333333333333333333333133333333333333133333333313333333333333333133333333333333333",
    "333333313313333133133333333333333333333333313333333333133333333333333333333333313333333333133333333333333333333333313333333333133333333333333333333333313333333",
    "3333333333333313333333333333333333133333333333333333333333313333333333133333333333333333333333313333333333133333333333333333333333313333333333133333333333333",
    "333333333333333333331331333313313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333331",
    "3333333333333333333333333333333333133333333333333333333333133333333333333333331333333333333333333333311333333333333333331333333333333333333333331333333333313",
    "3333313313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333331333333333313333333333333333333333333333333333333333",
    "3333333333313133333333333333333333333333333333333333333333333113333333333333333313331333333333333333333333333333333333331333333333333331333333333333333333333",
    "133333333333133133331331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333",
    "1333333333333333313333333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333133333333331333333333333333333333333333",
    "11333113333333333333333333313313333133133333333333333333333333313333333333133333333333333333333333313333333333133333333333333333333333313333333333133333333333333",
    "11333113333313333333333333333333311333333333333331333333333333333333313333333333333333333333113333333333333333313333333333333333333333313333333333133333333333333"][2*c.val+e.toNat]!

private theorem first_ok (q : Instruction) (l : Level) :
    elapsed (firstSteps l)=13 ∧
    checkSteps (one q l) (size l) 121 (beginWord q l) (firstSteps l)=true := by
  rcases q with ⟨u,v⟩
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem mid_ok (c : Case) :
    elapsed (middleSteps c)=91 ∧
    checkSteps (mid c) (width c) (798+size (level c)) (wide c) (middleSteps c)=true ∧
    759<width c ∧ (mid c).testBit 737=flag c ∧
    ((mid c).testBit 729 || (mid c).testBit 759)=enabled c := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 15000000 in
private theorem finish_ok (c : Case) (e : Bool) :
    elapsed (finishSteps c e)=455 ∧
    checkSteps (word (phase (written c e))) 102 (width c)
      (altered c e) (finishSteps c e)=true := by
  decide +revert +kernel

private theorem digits (c : Case) (e : Bool) :
    let u := altered c e
    low (written c e)=u.testBit 733 ∧ middle (written c e)=u.testBit 707 ∧
    high (written c e)=((u.testBit 744 ^^ u.testBit 750) ^^
      (u.testBit 737 && (u.testBit 729 || u.testBit 759))) := by decide +revert +kernel

variable {x y : Row} {c : Case}

theorem entry {q : Instruction} {l : Level} (a : At x (slot q y) (phase l)) :
    LeftEq (frame x 1) (Line.clock 42 y) ∧ Has (frame x 1) 0 (size l) (one q l) := by
  obtain ⟨p,g⟩ := readied (cmd_safe q) a.base
  constructor
  · intro i hi
    have u := g i hi
    rw [Routing.Op.turn,cmd_ticks,cmd_width,show i+↑(13:Nat)-↑(19:Nat)=i-6 by omega] at u
    exact u
  rw [Present,cmd_width] at p
  have f := sound (p.append a.data) (first_ok q l).2
  intro i hi
  rw [f i hi,frame,(first_ok q l).1]
  congr 1
  omega

variable (r : Initial x y c)
include r

private theorem prepared_mid : Has (run x 104) (-713) (width c) (mid c) := by
  obtain ⟨g,d⟩ := entry (q:=(empty c,true)) (l:=level c) r
  have pre : Has (frame x 1) (-798) 798 (prior 42) := by
    have f := Recurrent.before (x:=ground) (fun _ _ => rfl) 42 (by decide)
    intro i hi
    rw [g _ (by omega),command_word 42 y _ (by omega) (by omega)]
    exact f i hi
  have u := sound (pre.append d) (mid_ok c).2.1
  rw [(mid_ok c).1] at u
  intro i hi
  rw [u i hi]
  unfold frame
  rw [translate,← run_add]
  congr 1
  omega

theorem taps : run x 104 24=flag c ∧ (run x 104 16 || run x 104 46)=enabled c := by
  have u := prepared_mid r
  obtain ⟨_,_,n,a,b⟩ := mid_ok c
  rw [u 729 (by omega),u 759 n] at b
  exact ⟨(u 737 (by omega)).symm.trans a,b⟩

private theorem protected_left (e : Bool) : LeftEq (resume (branch x e)) y := by
  let v : Row := fun i => branch x e (i-48)
  have a : LeftEq v (frame x 8) := by
    intro i l
    cases e
    · rfl
    exact if_neg (show i-48≠24 by omega)
  have f := (entry (q:=(empty c,true)) (l:=level c) r).1
  rw [show 42=7+35 by decide,clock_add] at f
  have u := clock_read f
  rw [← frame_add] at u
  have g := clock_read (a.trans u)
  have same : frame v 35=resume (branch x e) := by
    funext i
    unfold frame v resume
    rw [translate]
    congr 1
    omega
  rwa [same] at g

private theorem marked (e : Bool) : Has (branch x e) (-713) (width c) (altered c e) := by
  cases e
  · rw [branch,altered,if_neg (by decide),if_neg (by decide)]
    exact prepared_mid r
  rw [branch,altered,if_pos rfl,if_pos rfl]
  have h := changed (prepared_mid r) 737
  rw [show (-713:Int)+↑(737:Nat)=24 by decide] at h
  exact h

theorem return_control (e : Bool) :
    At (resume (branch x e)) y (phase (written c e)) := by
  have v := sound (marked r e) (finish_ok c e).2
  rw [(finish_ok c e).1] at v
  refine ⟨protected_left r e,?_⟩
  intro i l
  rw [v i l,resume]
  congr 1
  omega

theorem wires (e : Bool) :
    let u := branch x e
    low (written c e)=u 20 ∧ middle (written c e)=u (-6) ∧
    high (written c e)=((u 31 ^^ u 37) ^^ (u 24 && (u 16 || u 46))) := by
  have n := (mid_ok c).2.2.1
  have f := marked r e
  have v := digits c e
  dsimp only at v
  rw [f 733 (by omega),f 707 (by omega),f 744 (by omega),f 750 (by omega),
    f 737 (by omega),f 729 (by omega),f 759 n] at v
  exact v

end Rule30.Two.Feedback.Oct
