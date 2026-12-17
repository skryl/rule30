import Rule30.TrackQuorumDenseBranch

/-! A sharp stationary identification date. An observer sound on
all Queue words of one of the eight-rule tables must wait at least
this long on any triggering input, even with arbitrary memory. -/
namespace Rule30.TrackQuorum.Dense
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def transcript (p : CTS.Program) (w : Word) (t : Nat) := run (row p w) t 0
def through (p : CTS.Program) (u v : Word) (t : Nat) :=
  ∀i,i≤t → transcript p u i=transcript p v i
def stamp (p : CTS.Program) (n : Nat) := date p (3*n+2)
def extend (w : Word) := w++[false]++tail (w++[false])

variable {p : CTS.Program} {w v : Word} {k n t : Nat}

theorem after (p : CTS.Program) (w u : Word) (l : t<date p (3*w.length+1)) :
    transcript p (w++u) t=transcript p w t := by
  have a := signed p (3*w.length+1)
  exact early p w u _ _ (by omega)

theorem enough (l : stamp p w.length≤t) (h : through p w v t) : w=v := by
  by_cases e : w=v
  · exact e
  obtain ⟨z,x,y,rfl,rfl,b⟩ := TrackQuorum.split e
  obtain ⟨d,a,c,r⟩ := TrackQuorum.mark p z b
  have m : date p (3*z.length+d)≤stamp p (z++x).length := by
    rw [stamp,List.length_append]
    by_cases q : 3*z.length+d=3*(z.length+x.length)+2
    · rw [q];exact Nat.le_refl _
    exact Nat.le_of_lt (order p (by omega))
  have f := (firstDifference r 0 (Int.le_trans (TrackQuorum.bound p _) (by omega))).2
  exact False.elim (f (h _ (Nat.le_trans m l)))

theorem extra (h : Style p) (w : Word) :
    w.length<(extend w).length ∧ (extend w).length≤w.length+6 ∧
      ¬Halts CTS.next CTS.halted (CTS.initial p (extend w)) := by
  refine ⟨?_,?_,dense h _⟩ <;>
    have a := short (w++[false]) <;>
    rw [extend,List.length_append,List.length_append,show [false].length=1 from rfl] <;>
    omega

theorem agree (p : CTS.Program) (w : Word) (t : Nat) (i : Int)
    (l : ↑t-i<↑(stamp p w.length)) :
    run (row p (extend w)) t i=run (row p w) t i := by
  have a := signed p (3*w.length+2)
  let u := tail (w++[false])
  have e : Queue.body (false::u)=2^2*(1+2*Queue.body u) := by
    rw [Queue.body,Bool.toNat_false];omega
  rw [extend,List.append_assoc]
  unfold stamp at l
  exact append p w e _ _ (by omega)

theorem sharp (h : Style p) (w : Word) (t : Nat) :
    (∀v,through p w v t → w=v) ↔ stamp p w.length≤t := by
  refine ⟨fun a => ?_,fun l _ g => enough l g⟩
  by_cases d : stamp p w.length≤t
  · exact d
  have e := a (extend w) fun i l => (agree p w i 0 (by omega)).symm
  exact False.elim (Nat.ne_of_lt (extra h w).1 (congrArg List.length e))

/-- Any family of sites and dates, and any rule assigning a verdict
to the entire family. A sound rule must reach the indicated lag. -/
theorem required {I : Type} (h : Style p) (site : I → Int) (time : I → Nat)
    (F : (I → Bool) → Prop)
    (hit : F (fun j => run (row p w) (time j) (site j)))
    (safe : ∀v,F (fun j => run (row p v) (time j) (site j)) →
      Halts CTS.next CTS.halted (CTS.initial p v)) :
    ∃j,↑(stamp p w.length)≤↑(time j)-site j := by
  apply Classical.byContradiction
  intro b
  have a (j : I) := agree p w (time j) (site j) (Int.lt_of_not_ge (fun r => b ⟨j,r⟩))
  exact (extra h w).2.2 (safe _ (by rw [funext a];exact hit))

theorem exact (p : CTS.Program) (w v : Word) (n : Nat) :
    through p w v (date p (3*n)) ↔ w.take n=v.take n := by
  constructor
  · intro h
    by_cases e : w=v
    · rw [e]
    obtain ⟨z,x,y,rfl,rfl,b⟩ := TrackQuorum.split e
    by_cases u : n≤z.length
    · rw [List.take_append_of_le_length u,List.take_append_of_le_length u]
    obtain ⟨d,a,c,r⟩ := TrackQuorum.mark p z b
    have f := (firstDifference r 0 (Int.le_trans (TrackQuorum.bound p _) (by omega))).2
    exact False.elim (f (h _ (Nat.le_of_lt (order p (by omega : 3*z.length+d<3*n)))))
  intro e i l
  have g (x : Word) : transcript p x i=transcript p (x.take n) i := by
    by_cases u : x.length≤n
    · rw [List.take_of_length_le u]
    have b : (x.take n).length=n := by rw [List.length_take];omega
    have y := after p (x.take n) (x.drop n) (t:=i)
      (Nat.lt_of_le_of_lt l (order p (by omega)))
    rwa [List.take_append_drop] at y
  rw [g w,g v,e]

end Rule30.TrackQuorum.Dense
