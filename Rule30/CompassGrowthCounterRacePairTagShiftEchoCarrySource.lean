import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapSmall

/-!
Independent bits in two disjoint pairs. The head y emits
four or six zeros. The x pair emits a four-bit letter. The
different phases at its return select the exclusive-or letter.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry

def zeros (n : Nat) : Tape := List.replicate n false
def T (x : Bool) : Tape := [!x,x,false,false]
def U (x : Bool) : Tape := [!x,x]++zeros 16
def rule : Nat → Tape
  | 0 => zeros 4
  | 1 => zeros 6
  | 2 | 4 | 7 => T false
  | 3 | 5 | 6 => T true
  | 8 | 12 | 15 => U false
  | 10 | 13 | 14 => U true
  | _ => []

def program : CTS.Program where
  size := 18
  positive := by decide
  rules p := rule p.val

abbrev Config := CTS.Config program
def cfg (i : Fin 18) (w : Tape) : Config := ⟨i,w⟩
def after (c : Config) := iterateSource CTS.next c
def source (w : Tape) := after (CTS.initial program w)
def writes (c : Config) (w : Tape) := c.tape.head?=some true ∧
    program.rules c.phase=w ∧ (CTS.next c).tape=c.tape.tail++w

def head (y x : Bool) : Tape := [!y,y,!x,x]++zeros 32
def input (n : Nat) (y x : Bool) := head y x++zeros (36*n)
def idle (n : Nat) := 36*(n+1)
def count (y : Bool) := 4+2*y.toNat
def staging (y x : Bool) := zeros (count y)++T x
def firstAt (n : Nat) (y : Bool) := idle n+count y
def testAt (n : Nat) (y : Bool) := firstAt n y+4
def loopAt (n : Nat) (y : Bool) := testAt n y+4
def firstPhase (y : Bool) : Fin 18 := if y then 6 else 4
def testPhase (y : Bool) : Fin 18 := if y then 10 else 8
def loopPhase (y : Bool) : Fin 18 := if y then 14 else 12

variable {i : Nat}

theorem plus (c : Config) (m j : Nat) : after c (m+j)=after (after c m) j := by
  unfold after
  induction m generalizing c with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem readBit (p : Fin 18) (w u : Tape) (l : i<w.length) :
    (after (cfg p (w++u)) i).tape.head?=w[i]? := by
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

theorem length (n : Nat) (y x : Bool) : (input n y x).length=idle n := by
  simp [input,head,zeros,idle];omega

theorem write_initial (n : Nat) (y x : Bool) :
    writes (source (input n y x) y.toNat) (zeros (count y)) ∧
    writes (source (input n y x) (2+x.toNat)) (T x) := by
  cases y <;> cases x <;> exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem zeros_add (m n : Nat) : zeros (m+n)=zeros m++zeros n := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change false::zeros (m+n)=false::(zeros m++zeros n)
    rw [ih]

theorem zero_run (i : Fin 18) (m : Nat) (w : Tape) :
    after (cfg i (zeros m++w)) m=cfg ⟨(i.val+m)%18,by omega⟩ w := by
  induction m generalizing i with
  | zero =>
    change cfg i w=_
    congr 1
    apply Fin.ext
    dsimp only
    omega
  | succ m ih =>
    change after (cfg ⟨(i.val+1)%18,by omega⟩ (zeros m++w)) m=_
    rw [ih]
    congr 2
    dsimp only
    omega

theorem half (w : Tape) : after (cfg 0 (zeros 18++w)) 18=cfg 0 w := zero_run 0 18 w
theorem short (w : Tape) : after (cfg 4 (zeros 14++w)) 14=cfg 0 w := zero_run 4 14 w
theorem initial_four (n : Nat) (y x : Bool) :
    source (input n y x) 4=cfg 4 (zeros 32++(zeros (36*n)++staging y x)) := by
  rw [staging,←List.append_assoc (zeros (36*n))]
  cases y <;> cases x <;> rfl

theorem load (n : Nat) (y x : Bool) :
    source (input n y x) 36=cfg 0 (zeros (36*n)++staging y x) := by
  rw [show 36=4+14+18 by decide,show (4+14+18)*n=36*n from rfl,source,plus,plus,←source,initial_four,
    show zeros 32=zeros 14++zeros 18 from zeros_add 14 18,List.append_assoc,short,half]

theorem delay_zero (n : Nat) (w : Tape) :
    after (cfg 0 (zeros (36*n)++w)) (36*n)=cfg 0 w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (36*n),plus,
      zeros_add,List.append_assoc]
    rw [show zeros 36=zeros 18++zeros 18 from zeros_add 18 18,List.append_assoc,
      show (36:Nat)=18+18 by decide,plus,half,half]
    exact ih

theorem ready (n : Nat) (y x : Bool) :
    source (input n y x) (idle n)=cfg 0 (staging y x) := by
  rw [idle,Nat.mul_succ,Nat.add_comm,source,plus,←source,load,delay_zero]

theorem present (n : Nat) (y x : Bool) :
    source (input n y x) (firstAt n y)=cfg (firstPhase y) (T x) := by
  rw [firstAt,source,plus,←source,ready]
  cases y <;> rfl

theorem transformed (n : Nat) (y x : Bool) :
    source (input n y x) (testAt n y)=cfg (testPhase y) (T (x ^^ y)) := by
  rw [testAt,source,plus,←source,present]
  cases y <;> cases x <;> rfl

theorem decision (n : Nat) (y x : Bool) :
    source (input n y x) (loopAt n y)=
      cfg (loopPhase y) (if x ^^ y then [] else U y) := by
  rw [loopAt,source,plus,←source,transformed]
  cases y <;> cases x <;> rfl

theorem transform_step (y x : Bool) :
    after (cfg (loopPhase y) (U x)) 18=cfg (loopPhase y) (U (x ^^ y)) := by
  cases y <;> cases x <;> rfl

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
