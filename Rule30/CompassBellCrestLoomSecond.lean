import Rule30.CompassBellCrestLoomRoute

/-!
For two unequal pairs at the same digit, the second report
exposed by cancellation corresponds to another actual mark
on the original CTS trajectory. The source step remains
total after its first marked configuration.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open Plan (Target)

theorem consumed (u v : Word) (q : Phase) :
    ∃z,iterateSource (@CTS.next target.prog) ⟨q,u++v⟩ u.length=
      ⟨Aligned.shift target q u.length,v++z⟩ := by
  induction u generalizing q v with
  | nil => exact ⟨[],by rw [List.append_nil,List.length_nil,Aligned.still _ _ _ (by decide)];rfl⟩
  | cons b u ih =>
    obtain ⟨z,g⟩ := ih (v++target.emit q b) (target.inc q)
    have t : CTS.next (p:=target.prog) ⟨q,(b::u)++v⟩=
        ⟨target.inc q,u++(v++target.emit q b)⟩ := by
      cases b <;> simp [CTS.next,Target.emit,Target.inc,List.append_assoc]
    exact ⟨_,by rw [List.length_cons,iterateSource,t,g,Aligned.increment,List.append_assoc]⟩

theorem skip (h : Nat) (p : Nat×Nat) (v : Word) :
    ∃z, state (pair h p++v) (8*stride h)=initial (v++z) := by
  obtain ⟨z,g⟩ := consumed (pair h p) v start
  rw [pairSize,Aligned.still _ _ _ (by change (8*stride h)%8=0;omega)] at g
  exact ⟨_,g⟩

theorem secondNow (h : Nat) (p q : Nat×Nat) (u : Word) (e : ¬even q) :
    target.marked (state (tape (h+1) [p,q] u)
      (8*(stride (h+1)+depth (h+1))+5)) := by
  have w : tape (h+1) [p,q] u=pair (h+1) p++(pair (h+1) q++body u) := by
    simp [tape,row]
  rw [w,show 8*(stride (h+1)+depth (h+1))+5=
    8*stride (h+1)+(8*depth (h+1)+5) by omega,state,Chain.plus (p:=target)]
  obtain ⟨z,g⟩ := skip (h+1) p (pair (h+1) q++body u)
  rw [state] at g
  rw [g]
  exact (((fires h e).append _).append _).first.2

theorem evenSpike (j : Nat) (d : Bool) : even (spike d (j+1)) := by
  unfold even spike;rw [Nat.pow_succ]
  cases d <;> simp

theorem another {h j : Nat} (l : j<h) (d : Bool) (u : Word) :
    target.marked (state (tape h [spike true j,spike d j] u)
      (8*position h 2 u.length 1 j+5)) := by
  induction h generalizing j u with
  | zero => omega
  | succ h ih =>
    cases j
    · rw [position,Nat.mul_one]
      exact secondNow _ _ _ _ (by unfold even;cases d <;> decide)
    case succ j =>
      have a : Tied [spike true (j+1),spike d (j+1)] := by
        intro p e
        rcases List.mem_cons.mp e with rfl|z
        · exact evenSpike _ _
        rw [List.mem_singleton] at z
        rw [z];exact evenSpike _ _
      have b := again h a u
      rw [show [spike true (j+1),spike d (j+1)].length=2 from rfl,
        down,List.map_cons,List.map_cons,List.map_nil,shrinkSpike,shrinkSpike] at b
      rw [position,show 8*(stride (h+1)*2+u.length+position h 2 (2*u.length) 1 j)+5=
        8*(stride (h+1)*2+u.length)+(8*position h 2 (2*u.length) 1 j+5) by omega,b.later]
      have f := ih (j:=j) (by omega) (Split.grow u)
      rw [Split.growth] at f;exact f

theorem secondMark {h j : Nat} (l : j<h) (d : Bool) :
    target.marked (state (double h j d) (8*atSecond h j+5)) := by
  rw [double,seed,atSecond,slot,show 8*(h+position h 2 1 1 j)+5=
    8*h+(8*position h 2 1 1 j+5) by omega,(header h _).later]
  exact another l d [true]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
