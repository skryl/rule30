import Rule30.TrackPairReadNinePauses

/-! A pair of isolated highs with three intervening lows needs two
different pauses. On the coast after an ordinary pause the permanent
eastern edge must interrupt silence before the next pause. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Single (span depth finish jump ray distance mark)
open TrackFlag.Walk (date edge epoch valid within)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000

def report (f : Nat → Bool) (v : Nat) :=
  mark f v ∧ ∃u,mark f u ∧ u+4≤v ∧ ∀t,u<t → t<v → f t=false

variable {p : CTS.Program} {e t u v n : Nat} {x : Row} {r : Int} {w : Word}

theorem atRay (h : path p t=r+↑t) (x : Row) :
    view p x t=frame x t r := by rw [view,h];rfl

theorem license (h : mark (view p x) u) :
    ∃t,u-1≤t ∧ t≤u+2 ∧ holds p t := by
  obtain ⟨l,a,b,c,d,e⟩ := h
  apply Classical.byContradiction
  intro z
  let r := path p (u-2)-↑(u-2:Nat)
  have m (j : Nat) (y : j≤4) : path p (u-2+j)=r+↑(u-2+j:Nat) := by
    induction j with
    | zero => rw [Nat.add_zero];unfold r;omega
    | succ j ih =>
      have no : ¬holds p (u-2+j+1) := fun g => z ⟨_,by omega,by omega,g⟩
      rw [holds,Nat.add_sub_cancel] at no
      have := speed p (u-2+j)
      have := ih (by omega)
      rw [←Nat.add_assoc]
      omega
  have v (j : Nat) (y : j≤4) : view p x (u-2+j)=frame x (u-2+j) r := atRay (m _ y) _
  apply Single.steady x (u-2) r
  · exact (v 0 (by decide)).symm.trans a
  · rwa [←v 1 (by decide),show u-2+1=u-1 by omega]
  · rwa [←v 2 (by decide),show u-2+2=u by omega]
  · rwa [←v 3 (by decide),show u-2+3=u+1 by omega]
  rwa [←v 4 (by decide),show u-2+4=u+2 by omega]

theorem spread (a : ∀j,j≤n → path p (t+j)=r+↑(t+j))
    (b : ∀j,j≤n → view p x (t+j)=false) : TrackFlag.Walk.clear x t r n := by
  have z (j : Nat) (g : j≤n) : frame x (t+j) r=false := (atRay (a j g) x).symm.trans (b j g)
  apply (TrackFlag.Walk.triangle ..).mp
  intro j l
  exact ⟨z _ (by omega),(TrackFlag.Walk.spread (z j (by omega))
    (by rw [Nat.add_assoc];exact z _ (by omega))).1⟩

theorem separate {s : Nat} (a : t<s) (h : holds p s)
    (b : ∀j,j<edge p e → level p (t+j)=level p t) : t+edge p e≤s := by
  by_cases l : t+edge p e≤s
  · exact l
  have c := b (s-t) (by omega)
  have d := b (s-1-t) (by omega)
  rw [Nat.add_sub_of_le (by omega : t≤s)] at c
  rw [Nat.add_sub_of_le (by omega : t≤s-1)] at d
  rw [holds,path,path,c,d] at h
  omega

theorem coast (a : epoch p t=e) (b : ∀j,j<edge p e → level p (t+j)=level p t)
    (l : u≤t+1) (y : t+edge p e≤v+2)
    (q : ∀j,u<j → j<v → view p ((Queue.code p).row w) j=false) : False := by
  let n := depth p (e+1)+TrackFlag.Glide.Raw.gap p
  let r := (1:Int)-↑(level p t)
  have h := room p e
  have m : 12≤level p t ∧ level p t≤depth p (e+1) := by
    have d := distance p e
    rw [level,a,amount]
    have w : 12≤depth p e := by unfold depth span;omega
    omega
  have g := spread (n:=n) (p:=p) (t:=t+2) (r:=r) (x:=(Queue.code p).row w)
    (fun j k => by
      rw [path,Nat.add_assoc,b (2+j) (by unfold n at k;omega)]
      unfold r;omega)
    (fun j k => q _ (by omega) (by unfold n at k;omega))
  have z := g (Queue.stop p) (by unfold r Queue.stop;omega)
    (by unfold r n TrackFlag.Glide.Raw.gap Queue.stop;omega)
  exact Bool.false_ne_true (z.symm.trans (Four.edge p w true _))

end Rule30.TrackPairRead.Nine
