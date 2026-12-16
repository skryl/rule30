import Rule30.QueueDialDrainCode

/-! The high veto is the actual last generated Queue head on
every emptying run. Its one-cell removal erases the raw high
parse and permanently protects the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
open Corridor (Band table)
open Compass.Pulse (Word)
open Train (ones)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three)
open Flare.Focus.Path (live)

def Operates (c : Fast.Clock) (w : Word) (i : Nat) :=
  let n := Binary.elapsed table w i
  let s := Flare.Focus.Path.state table w i
  Binary.State c s n ∧ Binary.parse c 6 (c.row n) i s.tape=true ∧
  ∃ k,0<k ∧ (∀d,Binary.Move c [3,3,0] (c.row n) d ↔ d=k) ∧
    n+k=Binary.elapsed table w (i+1) ∧ Binary.State c (CTS.next s) (n+k)

private theorem moving (c : Fast.Clock) (w : Word) {i : Nat}
    (d : Binary.Loaded c table) (e : c.E=Binary.age 0 w) (l : live table w (i+1)) :
    Operates c w i := Binary.move d e l

def Controls (c : Fast.Clock) (k n : Nat) :=
  c.row n (c.tap (k+1))=true ∧
  ∀i,¬triple (Corridor.trialAt c.x (c.P*n) (c.tap (k+1)+↑(c.P*n))) i

private theorem control (a : Band) (ys w : Word) (n : Nat)
    (h : ys.length+a.d≤a.room) (l : ones ys=0) (p : n≤a.last) (q : a.last≤n+a.count) :
    Controls (sender a ys h w) a.cmd n := by
  have y := a.control w (i:=a.last-n) (by omega)
  dsimp only at y
  rw [show a.last-(a.last-n)=n by omega] at y
  have x : (sender a ys h w).x=(a.read w).x := by
    rw [(physical a ys h w).1,setAt,Corridor.same _ ((none ys).mpr l),(a.clockData w).2]
  have e : (sender a ys h w).P=(a.read w).P :=
    (physical a ys h w).2.trans (a.clockData w).1.symm
  unfold Controls
  rw [Fast.Clock.row,pin,x,e]
  exact y.2

private theorem erased (c : Fast.Clock) (k n : Nat) (u : c.E+n=Binary.age k [true])
    (g : Controls c k n) :
    let v := Tower.trial (run c.x (c.P*n)) (c.tap (k+1)+↑(c.P*n)) false
    ¬Binary.Mark c [3,3,0] 2 (fun i => v (i+↑(c.P*n))) := by
  dsimp only
  apply Binary.noMark u
  constructor
  · change Tower.trial _ _ _ (c.tap (k+1)+↑(c.P*n)) ≠ c.row n (c.tap (k+1))
    rw [Tower.trial,if_pos rfl,g.1]
    decide
  intro i h
  change Tower.trial _ _ _ (i+↑(c.P*n))=c.row n i
  rw [Tower.trial,if_neg (by omega)]
  rfl

variable (xs ys : Word)

theorem progress (i : Nat) (l : live table (input xs ys) (i+1)) :
    Operates (clock xs ys) (input xs ys) i := moving _ _ (enabled ys xs) rfl l

theorem continued (l : 0<ones ys) (i : Nat) :
    Operates (clock xs ys) (input xs ys) i :=
  progress xs ys i (fun j _ => forever xs (pad xs.length) ys l j)

theorem decision :
    encoding.row (input xs ys)=(clock xs ys).x ∧
    Binary.Loaded (clock xs ys) table ∧
    (Crossing.read (encoding.row (input xs ys)) ↔
      Halts CTS.next CTS.halted (source xs (pad xs.length) ys)) := by
  rw [placed]
  exact ⟨(physical _ _ (room ys xs) (input xs ys)).1.symm,enabled ys xs,alarm ys xs⟩

variable (l : ones ys=0)
include l

theorem authentic :
    Operates (clock xs ys) (input xs ys) (rank xs ys) ∧
    Controls (clock xs ys) (rank xs ys) (appointment xs ys) :=
  ⟨progress xs ys _ (alive xs (pad xs.length) ys),
    control _ _ _ _ (room ys xs) l (inside xs ys l).1 (inside xs ys l).2⟩

theorem first : Watched.Control.Seven.Edge.Sound.Port.Vertical.first
    (three (board xs ys)) (band xs ys).first := by
  rw [board,setAt,Corridor.same _ ((none ys).mpr l)]
  exact (band xs ys).report

theorem erase :
    let c:=clock xs ys
    let n:=appointment xs ys
    let k:=rank xs ys
    let v := Tower.trial (run c.x (c.P*n)) (c.tap (k+1)+↑(c.P*n)) false
    ¬Binary.Mark c [3,3,0] 2 (fun i => v (i+↑(c.P*n))) := by
  have a := (Binary.reaches (c:=clock xs ys) (p:=table) (w:=input xs ys)
    (k:=rank xs ys) rfl (fun i h => alive xs (pad xs.length) ys i
      (Nat.lt_succ_of_lt h))).2.1
  rw [head xs ys l] at a
  exact erased _ _ _ a (authentic xs ys l).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
