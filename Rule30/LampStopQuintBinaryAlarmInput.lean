import Rule30.LampStopQuintBinaryAlarm

/-!
The detector extension preserves the checkerboard and blank
exteriors. A one-site change to a generated command bit diverts
the *entire* subsequent all-time alarm law to the edited program.
-/
namespace Rule30.LampStop.Quint.Binary.Alarm
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter
open Receiver (cap)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000

def cutoff (d n : Nat) := cap d-20-280*↑n

variable {x : Row} {d : Nat} {c b : Bool} {u v : List Bool} {s : State}

private theorem bound (d n : Nat) : cutoff d n ≤ port d n-13 := by
  have q := Receiver.bounded d
  unfold cutoff port
  omega

private theorem far {j k : Int} {y : Row} (m : Nat) (h : Past y k) (l : k≤j-4*↑m-13)
    (b : Bool) (s : State) : Past (pack j b s y m) (k-40*↑m) := by
  induction m generalizing j with
  | zero =>
    intro i g
    rw [pack,view,if_pos (by omega)]
    exact h i (by omega)
  | succ m ih =>
    have r := ih (j:=j-4) (by omega)
    intro i e
    rw [pack,plant,if_pos (by omega)]
    exact r.underneath (j:=j-3) (by omega) _ _ _ (by omega)

theorem west (d : Nat) (c : Bool) (v : List Bool) :
    Past (stock d c v) (cutoff d v.length) := by
  induction v with
  | nil => simpa [cutoff,stock] using finite d c
  | cons a v ih =>
    have q := bound d v.length
    have w : port d (v.length+1)-28=port d v.length := by unfold port;omega
    rw [stock,List.length_cons,
      show cutoff d (v.length+1)=cutoff d v.length-40*↑(7:Nat) by unfold cutoff;omega]
    exact far 7 ih (by omega) _ _

theorem exterior (v : List Bool) (s : State) (c : Bool) :
    Past (row v s c) (cutoff (time v.length) v.length) ∧
    (∀i,port (time v.length) v.length<i → row v s c i=false) ∧
    ∀r i,i<port (time v.length) v.length-13 → row v s c i=row v r c i := by
  have q := bound (time v.length) v.length
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [row,board,view,if_pos (by omega)]
    exact west _ _ _ _ l
  · intro i l
    rw [row,board,view,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [row,row,board,board,view,view,if_pos l,if_pos l]

theorem input (h : Fits x (port d (b :: v).length) (board d c (b :: v) s)) :
    x (port d (b :: v).length-14)=b := by
  rw [h _ (by omega),board,view,if_pos (by omega),stock,pack,List.length_cons]
  exact contact b (strip (fun _ _ => rfl))

theorem write (d : Nat) (c b e : Bool) (v : List Bool) (s : State) :
    put (board d c (b :: v) s) (port d (b :: v).length-14) e=board d c (e :: v) s := by
  funext i
  rw [put]
  split
  · rename_i z
    subst i
    exact (input (d:=d) (c:=c) (s:=s) (b:=e) (v:=v) (fun _ _ => rfl)).symm
  rename_i z
  rw [board,board,view,view,List.length_cons,List.length_cons]
  split
  · rename_i l
    rw [stock,stock,pack,pack]
    rw [List.length_cons] at z
    exact shared (changes b e) (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
      (fix (port d (v.length+1)-4) b e 0 0 _ 6 (by decide)) _ (by omega)
  rfl

theorem set (h : Fits x (port d (b :: v).length) (board d c (b :: v) s)) (e : Bool) :
    Fits (put x (port d (b :: v).length-14) e) (port d (e :: v).length)
      (board d c (e :: v) s) := by
  intro i l
  rw [←write d c b e v s,put,put,h _ l]

def pin (u v : List Bool) := port (time (u.length+1+v.length)) (v.length+1)-14

def edited (u v : List Bool) (s : State) (c b e : Bool) :=
  put (run (row (u ++ b :: v) s c) (70*u.length)) (pin u v) e

theorem redirect (u v : List Bool) (s : State) (c b e : Bool) (t : Nat) :
    run (row (u ++ b :: v) s c) (70*u.length) (pin u v)=b ∧
    (detector.fires (run (edited u v s c b e) t) ↔
      t+70*u.length=Dock.date (time (u ++ b :: v).length) ∧ flag (eval (u ++ e :: v) s)=c) := by
  have h : Fits (row (u ++ b :: v) s c) (port (time (u ++ b :: v).length) (u ++ b :: v).length)
      (board (time (u ++ b :: v).length) c (u ++ b :: v) s) := fun _ _ => rfl
  have a := run_prefix h
  have p : pin u v=port (time (u ++ b :: v).length) (b :: v).length-14 := by
    rw [pin,List.length_append,List.length_cons,show u.length+1+v.length=u.length+(v.length+1)
      by omega]
  rw [edited,p,append]
  exact ⟨input a,signal (set a e) (k:=70*u.length) (by
    rw [List.length_append,List.length_cons,List.length_cons];unfold time;omega) t⟩

end Rule30.LampStop.Quint.Binary.Alarm
