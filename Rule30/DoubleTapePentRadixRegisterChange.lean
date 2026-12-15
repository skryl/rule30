import Rule30.DoubleTapePentRadixRegisterDelay

/-!
A test at one chosen pass is literally a change to one physical
column on one or both input ticks. No later inputs are edited.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
set_option Elab.async false

def atHead (i : Nat) := 6566*i+555
def atLast (i : Nat) := 6566*i+559
def splice (x : Row) (i : Nat) (m : Bits) (t : Nat) :=
  if t<atHead i then run x t else
    let z := modify (run x (atHead i)) m.1
    if t<atLast i then run z (t-atHead i)
    else run (modify (run z 4) m.2) (t-atLast i)

def flipAt (x : Row) (d t : Nat) :=
  if t<d then run x t else run (Recurrent.toggle (run x d) (-256)) (t-d)

theorem same_head (x : Row) (i : Nat) : splice x i (true,false)=flipAt x (atHead i) := by
  funext t
  rw [splice,flipAt]
  dsimp only
  split
  · rfl
  split
  · rfl
  rw [modify,if_neg (by decide),modify,if_pos rfl,←run_add,
    show 4+(t-atLast i)=t-atHead i by unfold atHead atLast at *;omega]

theorem same_last (x : Row) (i : Nat) : splice x i (false,true)=flipAt x (atLast i) := by
  funext t
  rw [splice,flipAt]
  dsimp only
  rw [modify,if_neg (by decide : ¬false=true),modify,if_pos rfl,←run_add,←run_add,
      show atHead i+4=atLast i by rfl]
  by_cases l : t<atHead i
  · rw [if_pos l,if_pos (by unfold atHead atLast at *;omega)]
  rw [if_neg l,Nat.add_sub_of_le (by omega)]

private theorem whole (x : Row) (u : Nat) : within x (false,false) u=run x u := by
  rw [within];split
  · rfl
  split
  · change run (run x 555) (u-555)=_
    rw [←run_add,Nat.add_sub_of_le (by omega)]
  change run (run (run x 555) 4) (u-559)=_
  rw [←run_add,←run_add,show 555+(4+(u-559))=u by omega]

private theorem after (p : Program) (s : State) (i : Nat) (m : Bits) (j : Nat) (h : i<j) :
    rows p s (once i m) j=run (last (run (seed p s) (6566*i)) m) (6566*j-atLast i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [rows]
    by_cases l : j=i
    · subst j
      rw [(at_once p s i m i (by omega)).1,rows_quiet,once,if_pos rfl,
        show 6566*(i+1)-atLast i=6007 by unfold atLast;omega]
    rw [ih (by omega),once,if_neg l]
    change run (run (run (run (last (run (seed p s) (6566*i)) m) (6566*j-atLast i)) 555) 4) 6007=_
    rw [←run_add,←run_add,←run_add]
    rw [show 6566*j-atLast i+(555+(4+6007))=6566*(j+1)-atLast i by unfold atLast;omega]

theorem once_splice (p : Program) (s : State) (i : Nat) (m : Bits) :
    orbit p s (once i m)=splice (seed p s) i m := by
  funext t
  let j := t/6566
  let u := t%6566
  have d : 6566*j+u=t := Nat.div_add_mod _ _
  have l : u<6566 := Nat.mod_lt _ (by decide)
  rw [←d,at_time _ _ _ _ l,splice]
  dsimp only
  rcases Nat.lt_trichotomy j i with a|a|a
  · rw [(at_once p s i m j (by omega)).1,rows_quiet,once,if_neg (by omega),
      whole,←run_add,if_pos (by unfold atHead;omega)]
  · rw [a]
    rw [(at_once p s i m i (by omega)).1,rows_quiet,once,if_pos rfl,within]
    by_cases b : u<555
    · rw [if_pos b,←run_add,if_pos (by unfold atHead;omega)]
    rw [if_neg b,if_neg (by unfold atHead;omega : ¬6566*i+u<atHead i)]
    by_cases c : u<559
    · rw [if_pos c,if_pos (by unfold atLast;omega),head,←run_add,
        show 6566*i+u-atHead i=u-555 by unfold atHead;omega];rfl
    rw [if_neg c,if_neg (by unfold atLast;omega),last,head,←run_add,
      show 6566*i+u-atLast i=u-559 by unfold atLast;omega];rfl
  rw [after p s i m j a,once,if_neg (by omega),whole,←run_add,
    if_neg (by unfold atHead;omega),if_neg (by unfold atLast;omega),
    show 6566*j-atLast i+u=6566*j+u-atLast i by unfold atLast;omega,
    last,head,←run_add]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
