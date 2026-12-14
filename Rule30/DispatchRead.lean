import Rule30.DispatchRun

/-!
At every read replace the two instantaneous options in a separate
copy. Only the addressed cell matters for the result. The resulting
trajectory has the same unread program for every pair of replacements.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler

def options (n : Nat) (y : Row) (b g : Bool) : Row := fun j =>
  if j=site n-321 then b else if j=site n-322 then g else y j

def snapshot (p : Plan) (s : Bool) (n : Nat) :=
  run (computer p s) (date n+1231)

def test (p : Plan) (s : Bool) (n : Nat) (b g : Bool) :=
  options n (snapshot p s n) b g

theorem unchanged (p : Plan) (s : Bool) (n : Nat) (b g : Bool) (j : Int)
    (h : j≠site n-321) (k : j≠site n-322) :
    test p s n b g j=snapshot p s n j := by
  rw [test,options,if_neg h,if_neg k]

theorem actual (p : Plan) (s : Bool) (n : Nat) :
    let x := snapshot p s n
    x (site n-312)=address p s n ∧ x (site n-321)=(address p s n || (p n).1) ∧
    x (site n-322)=(p n).2 := by
  obtain ⟨_,_,_,_,_,_,_,b,g,a,_⟩ := orbit p s n
  exact ⟨a,b,g⟩

theorem clean (p : Plan) (s : Bool) (n : Nat) :
    test p s n (address p s n || (p n).1) (p n).2=snapshot p s n := by
  obtain ⟨_,b,g⟩ := actual p s n
  funext j
  rw [test,options]
  split
  · subst j;exact b.symm
  split
  · subst j;exact g.symm
  rfl

private theorem location (p : Plan) (s : Bool) (n : Nat) (b g : Bool) :
    edited (frame (advance (checkpoint (computer p s) n)) 61) b g=
      shift (test p s n b g) (site n+2210) := by
  funext j
  rw [edited,middle,shift,test,options,snapshot,show j+2149+site n+↑(61:Nat)=j+(site n+2210) by omega]
  simp only [show (j+(site n+2210)=site n-321)=(j= -2531) by apply propext;omega,
             show (j+(site n+2210)=site n-322)=(j= -2532) by apply propext;omega]

theorem resume (p : Plan) (s : Bool) (n : Nat) (b g : Bool) :
    Active p (2*(n+1)) (true,select (address p s n) g b)
      (shift (frame (test p s n b g) 1109) (site n+733)) := by
  have h := (ready p s n).load (certifiedLoad _ _)
  have v := h.2.choose b g (certifiedChoose _ _ _ _)
  rw [location,move] at v
  have e (y : Row) : shift (shift y (site n+2210)) (-1477)=shift y (site n+733) := by
    funext j
    rw [shift,shift,shift,show j+ -1477+(site n+2210)=j+(site n+733) by omega]
  rw [e] at v
  exact v

theorem reads (p : Plan) (s : Bool) (n : Nat) (b g : Bool) (k : Nat) :
    run (test p s n b g) (1109+2340*k) (site n-580-614*k)=
      execute p (n+1) (select (address p s n) g b) k := by
  have h := (future (resume p s n b g) k).1.read.2
  rw [shift,move,shift,← add,frame,
      show (-2422:Int)+ -2954*↑k+(site n+733)+↑(1109+2340*k:Nat)=site n-580-614*k by omega] at h
  exact h

theorem selective (p : Plan) (s : Bool) (n : Nat) (b g c d : Bool) :
    let output := fun (lo hi : Bool) => run (test p s n lo hi) 1109 (site n-580)
    let addr := snapshot p s n (site n-312)
    output b g=(if addr then !g else b) ∧
    (output b g=output c d ↔ if addr then g=d else b=c) := by
  have h (u v : Bool) :
      run (test p s n u v) 1109 (site n-580)=select (address p s n) v u := by
    have r := reads p s n u v 0
    rw [show site n-580-614*↑(0:Nat)=site n-580 by omega] at r
    exact r
  dsimp only
  rw [h,h,(actual p s n).1]
  cases address p s n <;> cases g <;> cases d <;> simp [select]

theorem feedback (p : Plan) (s : Bool) (n : Nat) :
    let y := snapshot p s n
    run (computer p s) (date n+2340) (site n-580)=
      if y (site n-312) then !(y (site n-322)) else y (site n-321) := by
  obtain ⟨_,_,_,_,_,_,_,b,g,a,o⟩ := orbit p s n
  dsimp only [snapshot]
  rw [a,g,b,o]
  cases address p s n <;> rfl

end Rule30.Rotor.Front.Pair.Dispatch
