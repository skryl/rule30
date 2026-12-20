import Rule30.BobbinRelayRailCountShift

/-!
An ordinary probe reports positivity at the first raw site of a
32-site block. The count remains available. Forcing just that site
low resets every count to zero. With a 28-site preamble a fresh
program bit selects increment or reset at a common width and depth.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def start8 (b : Bool) := pulse ++ [if b then cold else hot]
def port (b : Bool) := if b then high else low
def panel (b : Bool) (s : Tape) := Rec.concat (port b) 4 (Rec.concat wave28 28 s)
def instruction (b : Bool) (s : Tape) := fillTrace (start8 true) (panel b s)
def probe := instruction true
def block (b : Bool) (s : Tape) := Rec.concat wave28 28 (instruction b s)
def positive (k : Nat) := !(k==0)
def select (k : Nat) (v : Bool) := if v then k+1 else 0

variable {x s : Tape} {n k : Nat} {b : Bool}

theorem firstEight (h : Holds x n k) : trace x n 8=start8 (positive k) := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [Holds,show length (k+1)=8+(7*k+7) by unfold length;omega,join,more] at h
    exact (List.append_inj (show trace x n 8 ++ trace (passes x 8) n (7*k+7)=
      start8 (positive (k+1)) ++ body k from h) (size _ _ 8)).1

theorem remaining (h : Holds x n (k+1)) :
    trace (passes x 8) n (7*k+7)=body k := by
  rw [Holds,show length (k+1)=8+(7*k+7) by unfold length;omega,join,more] at h
  exact (List.append_inj (show trace x n 8 ++ trace (passes x 8) n (7*k+7)=
    start8 true ++ body k from h) (size _ _ 8)).2

theorem panelBit (s : Tape) (b : Bool) : panel b s 0=b := by cases b <;> rfl

theorem shared (s : Tape) : probe s=fillTrace (start8 false) (panel false s) := by
  have e : fill cold (panel true s)=fill hot (panel false s) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | i+4 =>
      have t (j : Nat) (hj : 2≤j) : panel true s j=panel false s j := by
        match j with
        | 0 | 1 => omega
        | 2 | 3 => rfl
        | j+4 =>
          simp only [panel,Rec.concat,if_neg (show ¬j+4<4 by omega)]
      rw [fill,fill,push,push,t _ (by omega),t _ (by omega),t _ (by omega)]
  exact congrArg (fillTrace pulse) e

theorem normal (h : Ready x n k (probe s)) :
    drop (passes x 8) n=panel (positive k) s := by
  apply restore _ (firstEight h.profile)
  rw [h.tail];cases k
  · exact shared s
  rfl

theorem program (h : Ready x n (k+1) (instruction b s)) :
    drop (passes x 8) n=panel b s :=
  restore (start8 true) (firstEight h.profile) h.tail

theorem clear (h : drop x n=panel false s) : Ready x (n+32) 0 s := by
  have f : Window x n 4 low := fun i hi => (congrFun h i).trans (if_pos hi)
  have e : drop x (n+4)=Rec.concat wave28 28 s := by rw [Rec.split,h,panel,Rec.tail]
  have w : Window x (n+4) 28 wave28 := fun i hi => (congrFun e i).trans (if_pos hi)
  exact ⟨markFromHot w (force f),by rw [show n+32=n+4+28 by omega,Rec.split,e,Rec.tail]⟩

theorem retain (h : drop x n=panel true s) (a : trace x n (7*k+7)=body k) :
    Ready x (n+32) (k+1) s := by
  have f : Window x n 4 high := fun i hi => (congrFun h i).trans (if_pos hi)
  have e : drop x (n+4)=Rec.concat wave28 28 s := by rw [Rec.split,h,panel,Rec.tail]
  exact append (n:=n+4) ⟨recover f a,e⟩

theorem measure (h : Ready x n k (probe s)) :
    passes x 8 n=positive k ∧ Ready (passes x 8) (n+32) k s := by
  have a := normal h
  constructor
  · exact (congrFun a 0).trans (panelBit _ _)
  cases k with
  | zero => exact clear a
  | succ k => exact retain a (remaining h.profile)

theorem choose (h : Ready x n k (block b s)) :
    passes x 8 (n+28)=b ∧ Ready (passes x 8) (n+60) (select k b) s := by
  have a := append (s:=instruction b s) h
  have e := program a
  refine ⟨(congrFun e 0).trans (panelBit _ _),?_⟩
  cases b with
  | false => exact clear (n:=n+28) e
  | true => exact retain (n:=n+28) e (remaining a.profile)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
