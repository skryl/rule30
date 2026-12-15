import Rule30.CompassBellApertureSevenReviseRead

/-!
One edit of the first generated control has a lasting effect on the
stationary report, no matter how many complete transits follow.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Revise
open PairGate (Gate eval)

variable {N : Nat}

theorem control (h : 0<N) (g : Gate) (a b : Bool) :
    run (initial N g a b) 774 (site N)=(!b) := by
  rw [Loop.shared N g a b _ (by unfold time;omega) _ (by unfold site;omega) (.inl (by unfold site;omega))]
  have q := Loop.atPort N 0 a b h 5
  rw [show (1+↑(Loop.indexAt N 0 5):Int)=site N by
    rw [Loop.indexAt,show Loop.column 5=16 by decide]
    unfold site;omega] at q
  exact q

theorem current (h : 0<N) (g : Gate) (a b : Bool) :
    intervene N (initial N g a b) (site N)=b ∧
    ∀ j : Int,j≠site N → intervene N (initial N g a b) j=run (initial N g a b) 774 j := by
  refine ⟨?_,fun j u => if_neg u⟩
  rw [intervene,flip,if_pos rfl,control h,Bool.not_not]

theorem later (h : 14≤N) (g : Gate) (a b : Bool) :
    Gap (intervene N (initial N g a b)) (time N-774)
      (paste (reader g) (run (intervene N (flight N a b)) (time N-774))) := by
  let r := delayRail (reader g) 774 (time N-774)
  have z : initial N g a b=paste (delayRail r 0 774) (flight N a b) := by
    unfold initial r
    exact congrArg (fun w => paste w (flight N a b))
      (by simpa only [Nat.zero_add,Nat.add_sub_of_le (show 774≤time N by unfold time;omega)]
        using Loop.delay_add (reader g) 0 774 (time N-774))
  have l := prelude r (d:=0) (n:=774) (standard N a b)
    (fun i u => quiet (N:=N) (by omega) a b i (by omega))
  have e : intervene N (initial N g a b)=paste r (intervene N (flight N a b)) := by
    rw [intervene,z,l.eq]
    funext i
    by_cases u : i≤0
    · rw [flip,if_neg (by unfold site;omega),paste,if_pos u,paste,if_pos u]
    simp only [intervene,flip,paste,if_neg u]
  rw [e]
  apply prelude _ (unchanged (by omega) a b)
  obtain ⟨_,k,v,_⟩ := bounds a b
  intro i u
  exact (edited (N:=N) (a:=a) (b:=b) (by omega)).2 i (by unfold time at u;unfold due;omega)

theorem both (h : 14≤N) (g : Gate) (a b : Bool) :
    let y := run (intervene N (initial N g a b)) (time N-774)
    y 15=true ∧ y 16=true := by
  dsimp only
  rw [(later h g a b).eq,paste,if_neg (by decide),paste,if_neg (by decide)]
  exact ⟨(position h a b 14 (by decide)).trans rfl,(position h a b 15 (by decide)).trans rfl⟩

theorem outcome (h : 14≤N) (g : Gate) (a b : Bool) :
    Result (intervene N (initial N g a b)) (eval g true true) (time N-774+49) := by
  have v := later h g a b
  have w := finalPair (position h a b) g
  rw [Result] at w ⊢
  split
  · rename_i z;rw [if_pos z] at w
    exact v.completes w
  rename_i z;rw [if_neg z] at w
  exact fun u => w (v.eventual.mp u)

theorem lasting (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ N≥14,∀ a b,
      let s := (install N g).row [a,b]
      Result s (p a b) (time N+49) ∧
      run s 774 (site N)=(!b) ∧
      (∀ j : Int,j≠site N → intervene N s j=run s 774 j) ∧
      intervene N s (site N)=b ∧
      (∀ i<774,¬alarm.fires (run s i)) ∧
      Result (intervene N s) (p true true) (time N-774+49) := by
  obtain ⟨g,q⟩ := every p
  refine ⟨g,?_⟩
  intro N h a b
  obtain ⟨z,u⟩ := q N a b
  refine ⟨z,?_⟩
  rw [wired]
  have k := current (N:=N) (by omega) g a b
  have v := outcome h g a b
  rw [u] at v
  refine ⟨control (by omega) g a b,k.2,k.1,?_,v⟩
  intro i l
  exact (prelude (reader g) (d:=0) (standard N a b) (information N a b).1).silent i
    (by unfold time;omega)

end Rule30.Watched.Control.Seven.Edge.Duet.Revise
