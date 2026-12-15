import Rule30.ForwardLoomMirrorBoard

/-! A one-site intervention at the comparison, or at any certified
writer or generated head, on the same physical installation. -/
namespace Rule30.ForwardLoom.Mirror
open HiddenTile
open Ash (period)
open Fir (view)

def flip (n : Nat) (vs : List Test) (d : Nat) (j : Int) :=
  Alder.change (board n vs) (cutoff vs.length+d) (-loc n vs.length+j)

def veto (n : Nat) (vs : List Test) (k d j : Nat) :=
  flip n vs (period*k+(8642+d)) (-8696+↑j)

theorem changed (x : Row) (i : Int) (d : Nat) (j : Int) (t : Nat) :
    Alder.change (view x i) d (-i+j) t=view (Alder.change x d j t) i := by
  rw [Alder.change,Alder.change,Fir.view_run,Fir.view_run]
  split
  · rfl
  rw [←Fir.view_run (Mast.flip _ _) _ _]
  apply congrArg (fun z => run z (t-d))
  funext k
  simp only [Mast.flip,view,view,Mast.flip,
    show (k= -i+j)=(i+k=j) by apply propext;omega]

variable {vs : List Test} {n k d j : Nat} {a : Int} {b : Bool}

theorem intervene (h : vs.length≤count vs) (l : d≤Elm.finish n) (r : -8696≤a)
    (v : Elm.Output (Alder.change (stage n vs) d a) (Elm.finish n) b) :
    Report (flip n vs d a) (atTime n vs.length) b := by
  have z : Elm.Output (Alder.change (field n vs) (cutoff vs.length+d) a) (atTime n vs.length) b := by
    rw [Elm.Output,atTime,Alder.resume]
    exact v
  have e : flip n vs d a=Elm.look
      (Alder.change (field n vs) (cutoff vs.length+d) a) (atTime n vs.length) := by
    funext u
    exact changed (field n vs) (loc n vs.length) (cutoff vs.length+d) a u
  rw [e]
  exact report (long _ _) ((output n h).modified z (Nat.add_le_add_left l _) r)

theorem reverse (n : Nat) (h : vs.length≤count vs) :
    Report (flip n vs 0 0) (atTime n vs.length) (!high vs) := by
  apply intervene h (by omega) (by decide)
  have p : Elm.Loaded menu n 0 (Mast.flip (stage n vs) 0) := by
    intro i hi
    rw [Mast.flip,if_neg (by omega)]
    exact prepare n h _ hi
  have v := p.output
  rw [same,Mast.flip,if_pos rfl,control n h] at v
  rw [Elm.Output,Alder.change,if_neg (by omega),run,Nat.sub_zero]
  exact v

theorem cancel (h : vs.length≤count vs) (l : k≤n) (e : Cedar.occupied (rack n vs k))
    (c : Oak.Strike d j) : Report (veto n vs k d j) (atTime n vs.length) false := by
  have v := (prepare n h).changed l e c
  rw [drop _ _ _ (by omega)] at v
  exact intervene h (by have := c.early;unfold Elm.finish period;omega) (by omega) v

theorem writer (h : vs.length≤count vs) (l : k≤n) (e : Cedar.occupied (rack n vs k)) :
    Report (Alder.change (board n vs) (cutoff vs.length+(period*k+8642))
      (-loc n vs.length-7958)) (atTime n vs.length) false := by
  have z := cancel h l e (d:=0) (j:=738) (Or.inl ⟨rfl,rfl⟩)
  rw [veto,flip,show -loc n vs.length+(-8696+↑(738:Nat))= -loc n vs.length-7958 by omega] at z
  exact z

theorem generated (h : vs.length≤count vs) (l : k≤n) (e : Cedar.occupied (rack n vs k)) :
    Report (Alder.change (board n vs) (cutoff vs.length+(period*k+8740))
      (-loc n vs.length-7865)) (atTime n vs.length) false := by
  have z := cancel h l e (d:=98) (j:=831) (Or.inr ⟨rfl,rfl⟩)
  rw [veto,flip,show -loc n vs.length+(-8696+↑(831:Nat))= -loc n vs.length-7865 by omega] at z
  exact z

end Rule30.ForwardLoom.Mirror
