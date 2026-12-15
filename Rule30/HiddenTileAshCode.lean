import Rule30.HiddenTileAshHold

/-! A single finite patch between fixed periodic exteriors.
The western period bound is large. Finite replays only require
the exact prefix in their light cone. -/
namespace Rule30.HiddenTile.Ash
open Two.Feedback.Five
open Routing.Op (Pins)
open Birch (Exterior)

variable {x : Row} {p s : Bool} {a d k t : Nat} {i : Int}

def bound := period+2^(2*period)

theorem periodic (p : Bool) :
    ∃a d,0<d ∧ a+d≤bound ∧ Exterior (ground p) a d := by
  obtain ⟨m,u,l,h,e⟩ := Guarded.bounded (circuit p)
  have span : Guarded.span (circuit p)=2*period := by
    rw [Guarded.span,(size p).1,(size p).2,Nat.max_eq_right (by omega)]
  rw [span] at h
  rw [(size p).2] at e
  refine ⟨period+m,u,l,?_,?_⟩
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left h _
  intro j
  have g := e false (-1-↑(period+m+j)) (by omega)
  rw [show (-1:Int)-↑(period+m+j)-↑u= -1-↑(period+m+j+u) by omega] at g
  exact ((initialized p false).1 _ (by omega)).symm.trans
    (g.trans ((initialized p false).1 _ (by omega)))

def install (p : Bool) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => ground p (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+2) => start p (w.head?.getD false) (-↑a+↑i.val)

theorem installed (l : 0<d) (e : Exterior (ground p) a d) (w : List Bool) :
    (install p a d l).row w=start p (w.head?.getD false) := by
  funext i
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    exact ((initialized ..).1 _ (by omega)).symm
  split
  · rw [show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  have h : 1<i := by omega
  simp [start,Guarded.constant,Guarded.seed,Period.read,show ¬i<0 by omega,
    show i≠0 by omega,show i≠1 by omega]

theorem literal (p : Bool) : Mast.flip (start p false) 0=start p true := by
  funext i
  rw [Mast.flip]
  by_cases h : i=0
  · rw [if_pos h,h,(initialized p false).2,(initialized p true).2];rfl
  simp [start,Guarded.constant,Guarded.seed,h]

theorem mechanism :
    ∃e : Encoding,Mast.flip (e.row [false]) 0=e.row [true] ∧
    (∀s,broken (run (e.row [s])) ↔ marked (e.row [s])) ∧
    (∀t,changed (run (e.row [true])) t ↔ gap t) ∧
    (∀k,Spruce.Window (tape (run (e.row [false]) (period*k))) false) ∧
    Oscillates (e.row [false]) period ∧
    (∀d,0<d → Oscillates (e.row [false]) d → period≤d) := by
  obtain ⟨a,d,l,_,h⟩ := periodic false
  refine ⟨install false a d l,?_⟩
  simp only [installed l h,List.head?_cons,Option.getD_some]
  exact ⟨literal _,fun s => (initialized false s).1.report,fun t => by rw [signal];simp,
    fun k => (idle_tests _ k).1,least false⟩

def build (p : Bool) : Nat → Row
  | 0 => fun _ => false
  | k+1 => (circuit p).make (build p k)

theorem supplied (p : Bool) (k : Nat) : Pins (build p k) (period*k) (ground p) := by
  induction k with
  | zero => intro i l h;omega
  | succ k ih =>
    have a := (circuit p).preserve ih
    rw [(size p).2] at a
    have z := (initialized p false).1
    intro i l h
    rw [build]
    exact (a i (by rw [Nat.mul_succ] at l;omega) h).trans
      ((z.loaded i h).symm.trans (z i h))

def finite (p s : Bool) (k : Nat) : Row := fun i =>
  if i<station-↑(period*k) then false
  else if i<0 then build p (k+1) i else if i=0 then s else decide (i=1)

theorem same (h : station-↑(period*k)≤i) : finite p s k i=start p s i := by
  rw [finite,if_neg (by omega)]
  split
  · rename_i q
    exact (supplied p (k+1) i (by unfold station period at *;omega) q).trans
      ((initialized p s).1 _ q).symm
  rename_i q
  simp [start,Guarded.constant,Guarded.seed,q]

theorem replay (h : station-↑(period*k)≤i-↑t) :
    run (finite p s k) t i=run (start p s) t i :=
  light_cone (fun _ _ _ => same (by omega))

theorem replayEdit (h : station-↑(period*k)≤i-↑t) (u : Nat) (j : Int) :
    Alder.change (finite p s k) u j t i=Alder.change (start p s) u j t i := by
  rw [Alder.change,Alder.change]
  split
  · exact replay h
  apply light_cone
  intro m _ _
  rw [Mast.flip,Mast.flip,replay (by omega : station-↑(period*k)≤m-↑u)]

end Rule30.HiddenTile.Ash
