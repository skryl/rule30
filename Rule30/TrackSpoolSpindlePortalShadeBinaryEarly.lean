import Rule30.TrackSpoolSpindlePortalShadeBinaryTest
import Rule30.TrackSpoolSpindlePortalShadePair

/-!
The terminating sample always lies strictly inside one prospective
group, even under the coarse worst-case bound on the rank distance.
The argument uses the forced low one ray behind the leading pair.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}

theorem preceding (p : state (push x) n=hot) (w : Blank (push x) n d) :
    ∀j<d,x (n+j)=true := by
  intro j
  induction j with
  | zero =>
    intro l
    have z := RingScan.emitted (push x) n
    rw [RingScan.recover,p,show push x n=false from w 0 l] at z
    exact z
  | succ j ih =>
    intro l
    have z := RingScan.emitted (push x) (n+(j+1))
    rw [RingScan.recover,w _ l,←Nat.add_assoc,open_next,RingScan.recover,ih (by omega)] at z
    exact z

theorem edges (h : Future x n (group k)) :
    Future x n (Front.input true) ∧ state (steps x (ticks k)) n=hot := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 1≤2^k from Nat.two_pow_pos _)
  have z := h
  rw [group,e,Nat.add_comm 1,more] at z
  obtain ⟨g,_⟩ := taken z rfl
  rw [group,e,Nat.add_comm 1,merge] at h
  have v : many clock j++many clock 1=(many clock j++clock.take 14)++[hot] := by
    rw [List.append_assoc];rfl
  rw [v] at h
  obtain ⟨_,h⟩ := taken h rfl
  rw [List.length_append,many,List.length_reverse,train_len,show clock.reverse.length=15 by rfl,
    List.length_nil,Nat.add_zero,show (clock.take 14).length=14 by rfl] at h
  rw [ticks,e,show 15*(1+j)=15*j+14+1 by omega,steps]
  exact ⟨(taken (u:=Front.input true) (v:=clock.drop 2) g rfl).1,(future_cons.mp h).1⟩

theorem possible (p : 0<k) :
    ∃x n,Future x n (group k) ∧ Blank x n (rank k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤k from p)
  have l : 0<2^r := Nat.two_pow_pos _
  obtain ⟨u,t,_⟩ := timing l false
  obtain ⟨e,h,s⟩ := wired u false false
  obtain ⟨w,_⟩ := Stage.unpack s
  have q := (split (issue e w h)).2
  have g := (forward e h s).2
  rw [signal,t,Bool.toNat_false,Nat.add_zero] at q
  rw [group,Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm]
  refine ⟨_,_,(taken q rfl).1,?_⟩
  intro j _
  exact (congrFun g j).trans (by simp [data])

theorem early (h : 0<k) : offset k<ticks k := by
  obtain ⟨x,n,p,w⟩ := possible h
  obtain ⟨q,t⟩ := edges p
  have r := (resetting p w).1
  have u : 3≤ticks k := by
    have e := Nat.two_pow_pos k
    unfold ticks
    omega
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le u
  rw [show ticks k=m+2+1 by omega,steps] at r t
  by_cases f : 2*m+1<rank k
  · exact False.elim (Bool.noConfusion ((Front.side q w f).symm.trans (preceding t r _ f)))
  unfold offset gap
  omega

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
