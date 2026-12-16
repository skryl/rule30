import Rule30.CompassGrowthCounterRacePairTagShiftPayloadClock

/-!
A fixed twelve-phase cyclic tag system. The input letter C carries
a choice between the productive phases 4 and 5. The result is a
new six-bit letter at the front of a twelve-bit appendant. Its
variable third bit is consumed in phase 2 or 3.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Tag

def X (x : Bool) : Tape := [true,false,x,false,false,false]
def A := X false
def C (x : Bool) : Tape := [false,false,false,false,!x,x]
def Y (x : Bool) : Tape := [false,true,false,x,false,false]

def program : CTS.Program where
  size := 12
  positive := by decide
  rules i :=
    if i.val=4 then X false++A else if i.val=5 then X true++A
    else if i.val=0 ∨ i.val=1 ∨ i.val=7 then A else []

abbrev Config := CTS.Config program
def place (g : Nat) : Fin 12 := if g%2=0 then 0 else 6
def cfg (g : Nat) (w : Tape) : Config := ⟨place g,w⟩
def after (c : Config) := iterateSource CTS.next c
def source (w : Tape) := after (CTS.initial program w)

def pack (b : Bool) (w : Tape) := if b then false::w else w
def drip (b : Bool) (g : Nat) := if b || decide (g%2=0) then A else []
def showX (b x : Bool) := if b then Y x else X x

variable {m n j i g : Nat} {x b : Bool} {w u : Tape} {v : Stream}

theorem plus (c : Config) (m j : Nat) : after c (m+j)=after (after c m) j := by
  unfold after
  induction m generalizing c with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem readBit (g : Nat) (w u : Tape) (prev : i<w.length) :
    (after (cfg g (w++u)) i).tape.head?=w[i]? := by
  have e (p : Fin 12) (w u : Tape) (l : i<w.length) :
      (after ⟨p,w++u⟩ i).tape.head?=w[i]? := by
    clear prev
    induction i generalizing p u w with
    | zero =>
      cases w with
      | nil => contradiction
      | cons => rfl
    | succ i ih =>
      cases w with
      | nil => contradiction
      | cons a w =>
        rw [List.length_cons] at l
        change (after (CTS.next ⟨p,a::(w++u)⟩) i).tape.head?=w[i]?
        rw [CTS.next]
        cases a
        · exact ih _ _ _ (by omega)
        simp only [if_true,List.append_assoc]
        exact ih _ _ _ (by omega)
  exact e _ _ _ prev

theorem consume (g : Nat) (b x : Bool) (w : Tape) :
    after (cfg g (pack b (X x++w))) 6 =
      cfg (g+1) (pack b (w++drip b g)) := by
  rcases show g%2=0 ∨ g%2=1 by omega with e|e
  · have h : place g=0 := by rw [place,if_pos e]
    have k : place (g+1)=6 := by rw [place,if_neg (by omega)]
    rw [cfg,cfg,h,k,drip,e]
    cases b <;> cases x <;> try rfl
    · change (⟨(6:Fin 12),(w++A)++[]⟩ : Config)=⟨(6:Fin 12),w++A⟩
      rw [List.append_nil]
    change (⟨(6:Fin 12),false::((w++A)++[])⟩ : Config)=⟨(6:Fin 12),false::(w++A)⟩
    rw [List.append_nil]
  have h : place g=6 := by rw [place,if_neg (by omega)]
  have k : place (g+1)=0 := by rw [place,if_pos (by omega)]
  rw [cfg,cfg,h,k,drip,e]
  cases b <;> cases x <;> simp [after,iterateSource,pack,CTS.next,program,X,A]
  all_goals exact of_decide_eq_true rfl

theorem write (j : Nat) (x : Bool) (w : Tape) :
    after (cfg (2*j) (C x++w)) 6=cfg (2*j+1) (w++(X x++A)) := by
  have h : place (2*j)=0 := by rw [place,if_pos (by omega)]
  have k : place (2*j+1)=6 := by rw [place,if_neg (by omega)]
  rw [cfg,cfg,h,k]
  cases x <;> rfl

theorem front (b x : Bool) (w : Tape) :
    pack b (X x++w)=showX b x++pack b w := by
  cases b <;> rfl

theorem width (b x : Bool) : (showX b x).length=6 := by cases b <;> rfl

theorem write_at (j : Nat) (x : Bool) (w : Tape) :
    let c := after (cfg (2*j) (C x++w)) (if x then 5 else 4)
    c.tape.head?=some true ∧ program.rules c.phase=X x++A ∧
    (CTS.next c).tape=c.tape.tail++(X x++A) := by
  have h : place (2*j)=0 := by rw [place,if_pos (by omega)]
  rw [cfg,h]
  cases x <;> exact ⟨rfl,rfl,rfl⟩

end Tag

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
