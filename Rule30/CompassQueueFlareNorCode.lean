import Rule30.CompassQueueFlareNorBridge

/-! A common encoding. On the long inputs, take the final and
fourth symbols for the next two Queue positions. Only the length
determines the preparation time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open Pulse (Word)
open Back (ahead)

def delay (w : Word) := if w.length<9 then 0 else w.length-1
def wire (w : Word) :=
  if w.length<9 then w else w.getLast?.toList ++ w[3]?.toList

def size (t : Nat) := 34+103*t
def install (t : Nat) (w : Word) :=
  Back.prepare (board (8*t) w) (ahead t+33) t

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (size (delay w)) =>
    install (delay w) (wire w) (site 0+↑i.val)

theorem endPoint (t : Nat) (w : Word) :
    run (install t w) t=board (8*t) w :=
  (Back.earlier (blank _ _) t).1

theorem armed (t : Nat) (w : Word) : Armed (install t w) (site 0) :=
  Back.armed (t:=t) (rest _ _).ready.armed (blank _ _)

theorem encoded (w : Word) : code.row w=install (delay w) (wire w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [(armed _ _).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [install,ahead,(Back.earlier (blank _ _) (delay w)).2 i (by unfold site size at *;omega)]
  simp [Watched.code,Period.read]

theorem direct (w : Word) (e : w.length<9) : code.row w=board 0 w := by
  rw [encoded,wire,delay,if_pos e,if_pos e]
  rfl

theorem wired (m : Nat) (b : Bool) :
    delay (tape m b)=depth m ∧ wire (tape m b)=(after m b).take 2 := by
  rw [delay,wire,length,if_neg (by unfold depth;omega),if_neg (by unfold depth;omega),
    Nat.add_sub_cancel]
  rw [tape,List.getLast?_append]
  cases b <;> exact ⟨rfl,rfl⟩

theorem placed (m : Nat) (b : Bool) : code.row (tape m b)=install (depth m) (after m b) := by
  rw [encoded,(wired m b).1,(wired m b).2]
  unfold install board fuel
  rw [←cropped]

theorem arrived (m : Nat) (b : Bool) :
    run (code.row (tape m b)) (depth m)=board (8*depth m) (after m b) := by
  rw [placed,endPoint]

theorem quiet (m : Nat) (b : Bool) (u : Nat) (h : u<depth m) :
    ¬Prefix.alarm.fires (run (code.row (tape m b)) u) := by
  rw [placed,Prefix.fires]
  exact Back.quiet (t:=depth m) (rest _ _).1 (blank _ _) u h

theorem firstHit (m : Nat) : first (code.row (tape m true)) (128+209*depth m) := by
  rw [placed,show 128+209*depth m=depth m+(128+26*(8*depth m)) by omega]
  exact Back.shifted (t:=depth m) (rest _ _).1 (blank _ _) (sent _ rfl)

theorem suppressed (m : Nat) : ¬rings (code.row (tape m false)) := by
  rw [placed,install,ahead,Back.eventual (t:=depth m) (rest _ _).1 (blank _ _)]
  exact silent _ (by intro e;cases e)

def orbit (m : Nat) (b : Bool) := clock (8*depth m) (after m b)

theorem ordinary (m : Nat) (b : Bool) (u : Nat) (i : Int) :
    (orbit m b).row u i=run (code.row (tape m b)) (depth m+2*u) (i+↑(2*u:Nat)) := by
  rw [run_add,arrived]
  rfl

theorem atTap (m : Nat) (b : Bool) :
    let x := code.row (tape m b)
    let c := orbit m b
    let t := depth m
    c.tap 4+2=29+104*↑t ∧
    run x (t+1) (28+104*↑t)=b ∧ run x (t+2) (29+104*↑t)=(!b) ∧
    (c.Mark 4 1 (c.row 1) ↔ b=true) ∧ (rings x ↔ b=true) := by
  have g := exposed (8*depth m) m b
  dsimp only at g ⊢
  rw [run_add,run_add,arrived,
    show 28+104*↑(depth m)=site (8*depth m)+19 by unfold site;omega,
    show 29+104*↑(depth m)=site (8*depth m)+20 by unfold site;omega]
  refine ⟨?_,g.2.1,g.2.2.1,g.2.2.2.1,?_⟩
  · rw [orbit,g.1];omega
  rw [placed,install,ahead,Back.eventual (t:=depth m) (rest _ _).1 (blank _ _)]
  exact g.2.2.2.2

theorem flip (m : Nat) (b : Bool) :
    Copy.flip (run (code.row (tape m b)) (depth m+2)) (29+104*↑(depth m))=
      run (code.row (tape m (!b))) (depth m+2) := by
  rw [run_add,run_add,arrived,arrived,
      show 29+104*↑(depth m)=site (8*depth m)+20 by unfold site;omega,swapped]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
