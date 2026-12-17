import Rule30.TrackFlagDuoFront

/-! A test cannot survive into the next epoch. Even a stray key
from the departure cluster must expire during the ensuing coast
because a long enough run of blank pairs would force a known high
on the rightmost occupied ray to be low. -/
namespace Rule30.TrackFlag.Walk.Duo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Queue (panel)
open Pulse (Word)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 2200000

def report (f : Nat → Sight) (t : Nat) :=
  (∃s,s+5≤t ∧ key f s=true ∧ ∀u,s≤u → u<t → f u=blank) ∧
  f t=tip ∧ f (t+1)=peak

variable {p : CTS.Program} {w : Word} {e s t : Nat}

theorem noCoast (p : CTS.Program) (w : Word) (e n f : Nat)
    (u : finish p e+8≤f) (y : f+n+1<edge p (e+1))
    (l : n=depth e+Glide.Raw.gap p+11)
    (b : ∀j,j<n → view p ((Queue.code p).row w) (f+j)=blank) : False := by
  have h : clear ((Queue.code p).row w) f (ray (e+1)) n :=
    (triangle ((Queue.code p).row w) f (ray (e+1)) n).mp fun j k =>
      (quietAt (after (p:=p) (t:=f+j) (e:=e) (by omega) (by omega)) _).mp (b j k)
  have c : frame ((Queue.code p).row w) f (Queue.stop p)=true :=
    TrackPairRead.Four.edge p w true f
  have q := h (Queue.stop p) (by unfold Queue.stop ray;omega) (by
    rw [l]
    unfold Queue.stop ray depth duration Glide.Raw.gap
    omega)
  exact Bool.false_ne_true (q.symm.trans c)

theorem expires (a : s≤finish p e+11)
    (b : ∀u,s≤u → u<t → view p ((Queue.code p).row w) u=blank) :
    t+1<edge p (e+1) := by
  let f := finish p e+11
  let n := depth e+Glide.Raw.gap p+11
  have m := long p e
  have y : f+n+1<edge p (e+1) := by unfold f n;omega
  by_cases z : t+1<edge p (e+1)
  · exact z
  have l : s≤f := a
  have u : finish p e+8≤f := by unfold f;omega
  exact False.elim (noCoast p w e n f u y rfl (fun j k => b (f+j) (by omega) (by omega)))

theorem recent (h : report (view p ((Queue.code p).row w)) t) :
    ∃e,valid p e ∧ finish p e≤t ∧
      ∀u,date p e≤u → u<t → view p ((Queue.code p).row w) u=blank := by
  obtain ⟨⟨s,m,y,u⟩,b,c⟩ := h
  obtain ⟨e,k⟩ := licensed y
  have v : date p e≤finish p e := Nat.le_add_right ..
  have l : date p e≤s := by rcases k with a|a <;> omega
  have f : t+1<edge p (e+1) := expires (e:=e) (by rcases k with a|a <;> omega) u
  have a := barrier (t:=t) (by omega) (u (t-1) (by omega) (by omega)) b c
  have z : finish p e≤t ∧ t≤finish p e+8 := by
    rcases a with j|j
    · have g := stationary (by omega) j (sameEpoch (e:=e) (by omega) (by omega))
      rcases g with g|g <;> omega
    have g := stationary (by omega) j (sameEpoch (e:=e) (by omega) (by omega))
    rcases g with g|g <;> omega
  rcases k with ⟨g,rfl⟩|k
  · exact ⟨e,g,z.1,u⟩
  omega

theorem exact (h : report (view p ((Queue.code p).row w)) t) :
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  obtain ⟨e,g,l,b⟩ := recent h
  have y : ∀u,date p e≤u → u<finish p e → view p ((Queue.code p).row w) u=blank :=
    fun u k r => b u k (by omega)
  have k : t=finish p e := by
    by_cases z : finish p e<t
    · have f := b (finish p e) (Nat.le_add_right ..) z
      have i := certify g y (by rw [f];rfl)
      have d : frame ((Queue.code p).row w) (finish p e) (ray e)=false := by
        rw [atRay (through g (by unfold finish;omega) (Nat.le_refl _)),blank,
          Int.sub_add_cancel,Prod.mk.injEq] at f
        exact f.2
      exact False.elim (Bool.false_ne_true (d.symm.trans (endPair i)))
    omega
  refine ⟨e,g,recognized g (certify g y ?_),k⟩
  rw [←k]
  rw [h.2.1];rfl

theorem full (g : valid p e) : 5≤duration e := by
  have := scale g
  unfold duration
  omega

theorem iffReport (a : Starts p) (w : Word) (t : Nat) :
    report (view p ((Queue.code p).row w)) t ↔
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  refine ⟨exact,?_⟩
  rintro ⟨e,g,h,rfl⟩
  obtain ⟨q,r,b⟩ := arrived g h
  exact ⟨⟨date p e,by have := full g;unfold finish;omega,unlock a g h,q⟩,r,b⟩

end Rule30.TrackFlag.Walk.Duo
