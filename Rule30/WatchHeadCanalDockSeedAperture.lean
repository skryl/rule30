import Rule30.WatchHeadCanalDockSeedClock
import Rule30.WatchHeadCanalDockTag

/-! The first aperture works for every nonempty input, including
arbitrary upper tape continuations. The physical detector has no
deadline input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Compass.Pulse (Word)
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

theorem add (z i j : Nat) : Ray.walk (Ray.walk z i) j=Ray.walk z (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Ray.walk,ih,Nat.add_succ,Ray.walk]

theorem repeat64 (k : Nat) : Ray.walk 1489 (64*k)=1489 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,←add,ih];decide +kernel

theorem pattern (v : Word) :
    Ray.walk 1489 (2*launch 3 v)=if v.head?.getD false then 1494 else 1495 := by
  rw [formula]
  cases v with
  | nil => decide +kernel
  | cons a v =>
    rw [body]
    cases a
    · rw [show 2*(2^3*(4+2*false.toNat+8*body v+1))=64*(1+2*body v)+16 by simp;omega,
        ←add,repeat64]
      exact (by decide +kernel : Ray.walk 1489 16=1495)
    rw [show 2*(2^3*(4+2*true.toNat+8*body v+1))=64*(1+2*body v)+48 by simp;omega,
      ←add,repeat64]
    exact (by decide +kernel : Ray.walk 1489 48=1494)

theorem change (w : Word) : (sender w).tap 4=pivot w := by
  have q : Rightmost (frame initial 32) initial (-80) := high.changed (by decide +kernel)
  have z := Ruler.front q (age w)
  rw [←Ruler.add, Nat.add_comm 32,Ruler.add] at z
  have e (i : Int) : board w i=frame initial (age w) (i+displacement w-↑(age w)) := by
    rw [board,slide,frame,Int.sub_add_cancel]
  have f (i : Int) : frame (board w) 32 i=
      frame (frame initial (age w)) 32 (i+displacement w-↑(age w)) := by
    rw [←Ruler.add,frame,forward,slide,frame]
    congr 1
    omega
  have h : Rightmost (frame (board w) 32) (board w) (pivot w) := by
    constructor
    · rw [f,e,show pivot w+displacement w-↑(age w)= -80 by unfold pivot;omega]
      exact z.1
    intro i hi
    rw [f,e]
    exact z.2 _ (by unfold pivot at hi;omega)
  exact ((sender w).change 4).unique h

variable (a : Bool) (v : Word)

theorem arrival : Top (run (board (a::v)) (2*first a v)) 0
    (if value a v then 1494 else 1495) := by
  have h := (exposed (a::v)).run (2*first a v)
  rw [add,join,pattern,alignment] at h
  intro i
  have e := h i
  rw [frame,show -↑(2*first a v:Nat)+↑i+↑(2*first a v:Nat)=(0:Int)+↑i by omega] at e
  exact e

theorem earlier (t : Nat) (h : t<2*first a v) :
    ¬detector.fires (run (board (a::v)) t) ∧ Tag.read (run (board (a::v)) t)=0 := by
  have z : run (board (a::v)) t 10=false := by
    have e : ∀ i≥(10:Int)-↑t, board (a::v) i=Edge.blank i := by
      intro i hi
      exact short _ _ (by rw [alignment];omega)
    have q : run Edge.blank t=Edge.blank := by
      clear h e
      induction t with
      | zero => rfl
      | succ t ih => rw [run,ih];rfl
    exact (light_cone (i:=10) (t:=t) (fun i l _ => e _ l)).trans (congrFun q 10)
  exact ⟨fun q => Bool.false_ne_true (z.symm.trans (necessary q).2),
    Classical.byContradiction fun q => Bool.false_ne_true (z.symm.trans (Tag.needed q))⟩

theorem heard {x : Row} {z : Nat} (p : Top x 0 z) (q : z%2^15=1494) :
    detector.fires x := by
  rw [matchesAt]
  intro i
  rw [p,←q,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]

theorem found :
    let x := sender (a::v)
    let t := 2*first a v
    x.tap 4+↑t=0 ∧ x.row (first a v) (x.tap 4)=(!value a v) ∧
    Tag.sample (run (board (a::v)) t)=some (4,value a v) ∧
    (detector.fires (run (board (a::v)) t) ↔ x.Mark 2 1 (x.row (first a v))) := by
  intro x t
  have q : x.tap 4+↑t=0 := by rw [change,alignment];unfold t;omega
  have h := arrival a v
  have l : run (board (a::v)) t 0=(!value a v) := by
    have e := h 0
    rw [Int.natCast_zero,Int.add_zero] at e
    exact e.trans (by cases value a v <;> decide)
  have k : Tag.read (run (board (a::v)) t)=4 :=
    (Tag.top (h.higher 1)).trans (by cases value a v <;> decide)
  refine ⟨q,?_,?_,?_⟩
  · change run (board (a::v)) t (x.tap 4+↑t)=_
    rw [q,l]
  · rw [Tag.sample,k,if_neg (by decide),l,Bool.not_not]
  apply Iff.trans _ (issued a v).2.2.2.2.symm
  constructor
  · intro d
    have p := (necessary d).1.1
    rw [l] at p
    simpa using p
  intro d
  rw [if_pos d] at h
  exact heard h (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
