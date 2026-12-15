import Rule30.CompassQueueFlareLoad

/-! The two instructions append 1 and 0 respectively. The mark is
the second instruction. The actual six-cell header has period four,
so the first generated mark on the tape [1] occurs at tick 196. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Copy
open Fast (Top Clock)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open CTS (Program next initial)

def program : Program where
  size := 2
  positive := by decide
  rules i := [decide (i.val=0)]

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;exact (show 1≤2 by decide)

def age (w : Word) := launch 0 w
def upper (w : Word) := Ray.walk (55<<<10) (4*(age w%32)+1)
def fuel (w : Word) := 2^18*upper w+0x37ab8
def board (n : Nat) (w : Word) := Rounds.install n (fuel w)
def code (n : Nat) := Rounds.code n fuel

theorem installed (n : Nat) (w : Word) : (code n).row w=board n w :=
  Rounds.encoded ..

theorem ready (n : Nat) (w : Word) : Armed (board n w) (site n) := by
  apply Rounds.armed
  unfold fuel
  omega

theorem retained (n : Nat) (w : Word) : Top (board n w) (site n+18) (upper w) := by
  have h := (Rounds.initial n (fuel w)).higher 18
  rw [show fuel w>>>18=upper w by
    rw [fuel,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (by decide)];omega] at h
  exact h

private def stage (e : Nat) := Ray.walk (55<<<10) (4*e+1)

private theorem payload : data program=[true,true,false,true] := by
  have e : width program=2 := by
    change max (Nat.log2 3) (max (Nat.log2 2) 0)+1=2
    simp [Nat.log2]
  apply List.ext_getElem
  · rw [Queue.length,e];rfl
  intro i hi hv
  change i<4 at hv
  let k : Fin program.size := ⟨i/2,by change i/2<2;omega⟩
  have u := cell program k (i%2) (by rw [e];omega)
  rw [e,show 2*k.val+i%2=i by dsimp [k];omega,List.getElem?_eq_getElem hi] at u
  change (data program)[i]=(signals (program.rules k)).testBit (i%2) at u
  rw [u]
  unfold k
  match i with
  | 0 => change (signals [true]).testBit 0=true;decide +kernel
  | 1 => change (signals [true]).testBit 1=true;decide +kernel
  | 2 => change (signals [false]).testBit 0=false;decide +kernel
  | 3 => change (signals [false]).testBit 1=true;decide +kernel
  | _+4 => omega

set_option maxHeartbeats 2000000 in
private theorem checks : ∀ e : Fin 32,
    let u := stage e.val
    (Ray.walk u 4>>>10=u>>>10) ∧
    Ray.walk u 64=u ^^^ 1 ∧
    (List.ofFn fun i : Fin (data program).length =>
      (Ray.walk u 3).testBit (10+1+i.val))=data program ∧
    u<2^16 := by
  rw [payload]
  decide +kernel

theorem returned (n : Nat) (w : Word) :
    ∀ i≥site n+↑(28:Nat), frame (board n w) (2^2) i=board n w i := by
  rw [show site n+↑(28:Nat)=site n+18+↑(10:Nat) by omega]
  exact (retained n w).returns (checks ⟨age w%32,by omega⟩).1

def clock (n : Nat) (w : Word) := Rounds.clock n (fuel w) 2 28 (age w) (returned n w)

theorem tap (n : Nat) (w : Word) : (clock n w).tap 4=site n+18 :=
  (clock n w).locate (retained n w) 4 (checks ⟨age w%32,by omega⟩).2.1

theorem enabled (n : Nat) (w : Word) : (clock n w).Enabled program :=
  (clock n w).calibration (retained n w) (k:=10)
    (by change site n+↑(28:Nat)=_;omega) (checks ⟨age w%32,by omega⟩).2.2.1

theorem blank (n : Nat) (w : Word) (i : Int) (h : site n+34≤i) : board n w i=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+18+↑k := ⟨(i-(site n+18)).toNat,by omega⟩
  rw [retained n w k]
  have b : upper w<2^16 := (checks ⟨age w%32,by omega⟩).2.2.2
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))

theorem observer (n : Nat) (w : Word) :
    Halts next target.marked (initial program w) ↔
      ∃ m, (clock n w).Report program.size (data program).length target.mark.val m 0 :=
  (clock n w).observer (p:=target) (enabled n w) (w:=w) rfl

def ticks (v : Bool) := if v then 49 else 3

theorem commanded (n : Nat) (v : Bool) :
    let c := clock n [v]
    (∀ t, c.Move program.size (data program).length (c.row 0) t ↔ t=ticks v) ∧
    c.State (next (initial program [v])) (ticks v) := by
  let c := clock n [v]
  have h := enabled n [v]
  have z : c.E+0=launch 0 [v] := rfl
  have g (t : Nat) : c.Move program.size (data program).length (c.row 0) t ↔ t=ticks v := by
    rw [c.move h z]
    cases v <;> rfl
  exact ⟨g,by simpa using ((c.transition h (c.start (w:=[v]) rfl)).2 (ticks v) ((g _).mpr rfl)).2⟩

theorem firstMark (n : Nat) :
    let c := clock n [true]
    ¬target.marked (initial program [true]) ∧
    target.marked (next (initial program [true])) ∧
    c.Mark program.size target.mark.val (c.row 49) ∧
    c.parse (c.row 49) 3 [true]=true ∧
    Rightmost (c.row 49) (c.row 33) (site n+18) := by
  let c := clock n [true]
  have m : target.marked (next (initial program [true])) := ⟨rfl,rfl⟩
  have z : c.E+49=launch 3 [true] := rfl
  refine ⟨fun v => (by have h : (0:Nat)=1 := congrArg Fin.val v.1;omega),m,
    (c.mark (p:=target) (commanded n true).2).mp m,
    (c.parsed z ..).mpr ⟨rfl,rfl⟩,?_⟩
  have b := c.contrast (w:=[]) (m:=33) z rfl
  rw [show c.tap (3+1)=site n+18 from tap n [true]] at b
  exact b

theorem wrote (n : Nat) :
    run (board n [true]) 195 (site n+213)=true ∧
    run (board n [true]) 196 (site n+214)=false := by
  have h (t : Nat) : run (board n [true]) t (site n+18+↑t)=(Ray.walk (upper [true]) t).testBit 0 := by
    have b := (retained n [true]).run t 0
    rw [Int.natCast_zero,Int.add_zero] at b
    exact b
  rw [show site n+213=site n+18+↑(195:Nat) by omega,h,
    show site n+214=site n+18+↑(196:Nat) by omega,h]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Copy
