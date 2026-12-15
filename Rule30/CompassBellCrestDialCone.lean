import Rule30.CompassBellCrestDialMount

/-!
Every finite cone around the detector agrees with one finite
program run. Thus the entire alternating suffix and archive
are free, even when observing an unbounded sequence of times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Watched (Locked alarm)
open Watched.Control (input probe Gap First)
open Watched.Control.Store (Held)
open Center.Reverse (word)

variable {u : Stream} {w : Word} {d n : Nat}

def copy (u : Stream) (w : Word) (n : Nat) := word (board u w) 2 (12+n)

theorem fresh (u : Stream) (w : Word) (n : Nat) : Held (copy u w n) true := by
  have q : Watched.Match (copy u w n) 53 12 := by
    intro i l
    rw [copy,Center.word_bit _ _ (by omega),agrees _ _ _ (by unfold stop;omega),
      raw,if_pos (by omega)]
    exact Watched.Control.operand _ _ _
  refine ⟨?_,(q 0 (by decide)).trans rfl⟩
  rw [Locked,q.clip]
  decide

theorem finiteEq (u : Stream) (w : Word) (n : Nat) (j : Int) (l : j≤13+↑n) :
    board u w j=finite u (copy u w n) j := by
  by_cases h : j<2
  · rw [agrees _ _ _ (by unfold stop;omega),raw,if_pos (by omega)]
    by_cases f : j=1
    · subst j
      simp only [finite,input,Watched.Control.launch,Watched.Control.edge,
        Nat.testBit_shiftLeft]
      rfl
    obtain ⟨k,rfl⟩ : ∃ k : Nat,j= -↑k := ⟨(-j).toNat,by omega⟩
    rw [finite,finite,input,input,Watched.Control.launch,Watched.Control.launch,
      Watched.Control.left,Watched.Control.left]
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=2+↑i := ⟨(j-2).toNat,by omega⟩
  rw [finite,Watched.Control.operand,copy,Center.word_bit _ _ (by omega)]

theorem same (u : Stream) (w : Word) {t : Nat} {j : Int} (v : t≤n) (l : j≤13) :
    run (board u w) t j=run (finite u (copy u w n)) t j :=
  light_cone (fun i _ h => finiteEq _ _ _ _ (by omega))

theorem alarmEq (u : Stream) (w : Word) {t : Nat} (v : t≤n) :
    alarm.fires (run (board u w) t) ↔ alarm.fires (run (finite u (copy u w n)) t) := by
  rw [Watched.alarm_iff,Watched.alarm_iff,same u w v (show (0:Int)≤13 by decide),
    same u w v (show (1:Int)≤13 by decide)]

def scene (u : Stream) (w : Word) (d : Nat) := run (board u w) (400*d)

theorem age (v : u≠[]) (l : Live u d) (w : Word) :
    scene u w d 2=decide (d=0) := by
  rw [scene,same u w (Nat.le_refl _) (by decide)]
  exact (clock (fresh ..) v l).1

theorem silent (v : u≠[]) (l : Live u d) (w : Word) (t : Nat) (h : t<400*d) :
    ¬alarm.fires (run (board u w) t) := by
  rw [alarmEq u w (Nat.le_refl _)]
  exact (clock (fresh ..) v l).2 t h

theorem hit (f : Fault u d) (w : Word) : First (board u w) (400*d+301) := by
  have g := fires (fresh u w (400*d+301)).lock f
  exact ⟨(alarmEq _ _ (Nat.le_refl _)).mpr g.1,
    fun t l => mt (alarmEq _ _ (Nat.le_of_lt l)).mp (g.2 t l)⟩

theorem operands (l : Live u d) (m : d<u.length) (w : Word) :
    let x := run (board u w) (400*d+delay (test u d))
    x (-1)=(test u d).2 ∧ x 2=(test u d).1 ∧
      run (board u w) (400*d+300) 2=((test u d).1 ^^ (test u d).2) := by
  let n := 400*d+delay (test u d)+300
  dsimp only
  rw [same u w (n:=n) (by unfold n;omega) (by decide),
    same u w (n:=n) (by unfold n;omega) (by decide),
    same u w (n:=n) (by unfold n;omega) (by decide)]
  exact inputs (fresh ..).lock l m

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
