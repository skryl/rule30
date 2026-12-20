import Rule30.GridRevisitPhaseWheelProgram
import Rule30.HiddenFollowPhaseTapInput

/-!
After a finite program, two ordinary true plates return the joint
register unchanged forever. The phase and the extra clock period
are both retained on this orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Hold
open HiddenFollow.Phase (Border pair Cold span body
  distance finish elapsed)
open HiddenFollow.Phase.Tap (Supply background supply)
open Ruler (frame)

def idle (j : Int) (p : Nat) : Row :=
  fun i => if i<j then background p (j-1-i).toNat else (pair p).testBit (i-j).toNat

def Held (x : Row) (j : Int) (i : Fin 4) :=
  Edge x j .a i ∧ ∀r,r<j → x r=idle j 30 r

def program (v : List Op) := tape 0 v (idle (-(935*↑v.length)) 30)
def row (i : Fin 4) (v : List Op) := launch (program v) 0 i

variable {x : Row} {j : Int} {p : Nat} {i : Fin 4}

theorem ready (j : Int) (p : Nat) : Supply (idle j p) j p :=
  supply (fun _ l => if_pos l)

theorem skip (h : Supply x j p) (k : Nat) :
    Supply x (j-1194*↑k) (p+13*k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [show j-1194*↑(k+1:Nat)=j-1194*↑k-↑(span true) by unfold span;simp;omega,
      show p+13*(k+1)=p+13*k+13 by omega]
    exact ih.tail

theorem agrees (h : Supply x j p) (r : Int) (l : r<j) :
    x r=idle j p r := by
  let u := (j-1-r).toNat
  let k := u/1194
  let a := 1193-u%1194
  have w : span true=1194 := rfl
  have g := (skip h k).head a (by unfold a;omega)
  rw [idle,if_pos l,HiddenFollow.Phase.Tap.background,←g]
  congr 1
  unfold a k u
  omega

theorem carry (h : Held x j i) :
    Held (run x 1776) (j-612) i := by
  have u : Supply x j 30 := fun n => ((ready j 30) n).congr (fun r l => (h.2 r l).symm)
  have w : Cold x j Lane.a.phase [true,true] := u 2
  have a := h.1.go w
  have d : distance [true,true]=2388 := rfl
  have e := (by decide : ∀i,
    finish (Lane.a.state i) [true,true]=Lane.a.state i ∧
    Lane.a.offset i+elapsed (Lane.a.state i) [true,true]=1776+Lane.a.offset i) i
  rw [d,e.1,e.2,show Lane.a.phase+13*[true,true].length=56 by rfl,
    show j-↑(2388:Nat)=j-2388 by omega] at a
  have b := move (k:=30) a (by decide)
  rw [show j-2388+↑(1776:Nat)=j-612 by omega] at b
  have q := (skip u 2).wait (t:=1776) (q:=30) (by
    rw [show j-1194*↑(2:Nat)=j-2388 by omega]
    exact fun s l => a.1 s (by omega)) (by decide)
  refine ⟨b,fun r l => ?_⟩
  have f := agrees q (r-1776) (by omega)
  rw [frame,show r-1776+↑(1776:Nat)=r by omega,idle,if_pos (by omega),
    show (j-1194*↑(2:Nat)-1-(r-1776)).toNat=(j-612-1-r).toNat by omega] at f
  rw [idle,if_pos l,f]

theorem stored (h : Held x j i) (k : Nat) :
    Held (run x (1776*k)) (j-612*↑k) i := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [show 1776*(k+1)=1776*k+1776 by omega,run_add,
      show j-612*↑(k+1:Nat)=j-612*↑k-612 by omega]
    exact carry ih

theorem entered (i : Fin 4) (v : List Op) :
    Held (run (row i v) (2647*v.length)) (-(935*↑v.length)) (execute v i) := by
  obtain ⟨a,b⟩ := starts (program v) 0 i
  unfold program at a b
  have g := flow a b
  rw [Int.zero_sub] at g
  exact g

theorem infinite (i : Fin 4) (v : List Op) (k : Nat) :
    Held (run (row i v) (2647*v.length+1776*k))
      (-(935*↑v.length)-612*↑k) (execute v i) := by
  rw [run_add]
  exact stored (entered i v) k

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Hold
