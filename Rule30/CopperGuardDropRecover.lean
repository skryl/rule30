import Rule30.CopperGuardDropCross

/-!
Same-site recovery. On the unedited positive trajectory,
each earlier head has a fastest-route blocking site. In a pair
of comparisons the early bit loses its fastest path there, then
the later successful bit changes that very site. The two tests
do not assume that every possible slower path is erased.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Watched (alarm)

def AtSite (n i s r : Nat) (p : Int) :=
  let u := emitter n i s
  let x := row n s
  let y := changed n i s
  p=u-↑r-1 ∧
  1≤r ∧ Cut x y u r ∧
  run x r p=true ∧
  run x r (p+1)≠run y r (p+1) ∧
  run x (r+1) p=run y (r+1) p ∧
  ∃ j, s+r+1<T n+j ∧ T n+j<(socket n).due ∧
    (socket n).origin-p<↑j ∧
    run (initialRow n false) (T n+j) p≠GuardRetry.edited n false (T n+j) p

theorem through (n j : Nat) (h : j<skips n) :
    let i := GuardRetry.slot j
    ∃ s<T n, Window n i s ∧ physicalBit n i s=false ∧
      ∃ r p, 41≤p ∧ p+8<(socket n).origin ∧ AtSite n i s r p := by
  obtain ⟨_,_,s,l,w,b,_,_,d,_⟩ := dropped n j h
  obtain ⟨_,r,g,f,z⟩ := d
  let i := GuardRetry.slot j
  let u := emitter n i s
  let p := u-↑r-1
  have e : u+16<(socket n).origin := behind h w
  have a : r+41<u.toNat := f
  have k : 41≤p := by unfold p;omega
  have m : p+8<(socket n).origin := by unfold p;omega
  obtain ⟨j',t,r',v⟩ := scattered n p (by omega) m
  refine ⟨s,l,w,b,r,p,k,m,rfl,g,z,z.2.1,?_,?_,j',?_,?_,r',v⟩
  · rw [show p+1=u-↑r by unfold p;omega]
    exact z.1 r (Nat.le_refl _)
  · exact z.2.2.2 _ (Nat.lt_succ_self r) p
      (by change p≤u-↑(r+1:Nat);unfold p;omega)
  · unfold p at r';omega
  exact Nat.add_lt_add_left t _

theorem sameSite (n : Nat) :
    (∀ j<2+2*n, let i := GuardRetry.slot j
      ∃ s<T n, Window n i s ∧ physicalBit n i s=false ∧
        ∃ r p, 41≤p ∧ p+8<(socket n).origin ∧ AtSite n i s r p) ∧
    Watched.Control.First (initialRow n false) (130*T n+201) ∧
    (∀ t, ¬alarm.fires (run (initialRow n true) t)) ∧
    (∀ t, ¬alarm.fires (GuardRetry.edited n false t)) :=
  ⟨through n,(recovered n).2.2⟩

end Rule30.Copper.GuardDrop
