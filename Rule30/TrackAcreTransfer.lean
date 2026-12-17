import Rule30.TrackAcreCapture

/-! The post-replacement observation uses only the new row from
tick 283 onward. For an odd incoming length, removing the extra
Y1 switches the phase and agrees with the complete next CTS pass. -/
namespace Rule30.TrackAcre
open Watched.Control.Seven.Edge.Sound
open RelayGate
open TrackRibbon (Group useful burst program odd midway)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def replace (u v : List Group) (g : Group) (b : Bool) : Row := fun k =>
  if lower u v<k ∧ k≤stop (total u v) u.length then run (row u v g b false) 283 k
  else run (row u v g b true) 283 k

theorem splice (u v : List Group) (g : Group) (b : Bool) :
    replace u v g b=run (row u v g b false) 283 := by
  funext j
  rw [replace]
  split
  · rfl
  exact ((isolated u v g b).2.2 j (by omega)).symm

def later (r : Row) (n j : Nat) := TrackBrake.trim
  (TrackRibbon.last.map (TrackRibbon.probe (TrackRibbon.frameAt r 283 n (index j))))
def consume (r : Row) (n : Nat) : Nat → Nat → Word
  | _,0 => []
  | i,m+1 => later r n i ++ consume r n (i+1) m
def measure (x r : Row) (n m : Nat) : TrackRibbon.Triple :=
  ((gather x n 0 m).1,capture x r n 0 m,consume r n 0 m)

theorem delayed (x : Row) (n j k : Nat) :
    consume (run x 283) n j k=(gather x n j k).2.2 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have l : 283≤Fold.letter (index j) := Nat.le_trans (by decide) (time j).2
    have e : TrackRibbon.frameAt (run x 283) 283 n (index j)=TrackRibbon.focus x n (index j) := by
      funext i
      rw [TrackRibbon.frameAt,TrackRibbon.focus,←run_add,Nat.add_sub_of_le l]
    rw [consume,later,e,ih,gather]
    rfl

theorem unedited (gs : List Group) (b : Bool) :
    let x := install gs b
    measure x (run x 283) (count gs.length) gs.length=
      TrackRibbon.sourceTapes (TrackRibbon.input gs b) := by
  dsimp only
  rw [measure,delayed,same _ _ _ _ _ (by intro;intros;rfl),all]

theorem unselected (w z : Word) (a b : Bool) (h : odd w=true) :
    Track.thin (w++a::z)=Track.thin (w++b::z) := by
  induction w using Track.thin.induct with
  | case1 => contradiction
  | case2 x => rfl
  | case3 x y w ih =>
    have q : odd w=true := by
      unfold odd at *
      simp only [decide_eq_true_eq,List.length_cons] at *
      omega
    rw [List.cons_append,List.cons_append,Track.thin,List.cons_append,List.cons_append,Track.thin,ih q]

theorem expand (u v : List Group) (g : Group) (d : Bool) :
    burst (groups u v g d)=burst u ++ Track.emit program d ++ burst v := by
  simp [burst,groups,TrackRibbon.useful,set,List.flatMap_append]

theorem shifted (u v : List Group) (g : Group) (h : odd (burst u)=true) :
    Code.pass (midway (short u v))=Code.pass (midway (burst (groups u v g false))) := by
  rw [TrackRibbon.restart,TrackRibbon.restart,expand,short]
  change Weave.start _ (odd (burst u++true::burst v),Track.thin (burst u++true::burst v))=
    Weave.start _ (odd (burst u++[false]++burst v),Track.thin (burst u++[false]++burst v))
  rw [List.append_assoc,List.singleton_append,unselected _ _ true false h]
  simp only [odd,List.length_append,List.length_cons]

theorem intervention (u v : List Group) (g : Group) (b : Bool) (h : odd (burst u)=true) :
    let x := row u v g b true
    let r := replace u v g b
    let m := midway (short u v)
    measure x r (total u v) (u.length+1+v.length)=
      (Weave.input (burst (groups u v g true)),m.tape,(Code.pass m).tape) := by
  have z (a : Bool) :
      gather (row u v g b a) (total u v) 0 (u.length+1+v.length)=
        TrackRibbon.report (burst (groups u v g a)) false := by
    have c := gathered (groups u v g a) [] (groups u v g a) b rfl
    rw [amount,show (groups u v g a).length=u.length+1+v.length by
      simp [groups];omega] at c
    exact c
  dsimp only
  rw [measure,splice,altered,delayed,z,z,shifted u v g h,TrackRibbon.restart,
    TrackRibbon.report,TrackRibbon.report,TrackRibbon.even,TrackRibbon.even]
  rfl

end Rule30.TrackAcre
