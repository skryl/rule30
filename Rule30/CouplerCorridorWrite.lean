import Rule30.CouplerCorridorThird

/-! A literal generated bit at the lamp sample, no later than
the next launch. A high head always has a nonempty production. -/
namespace Rule30.Coupler.Corridor.Bobbin
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

theorem costBound (j : Nat) (b : Bool) (w : Word) :
    skip j false≤cost source j b w ∧
    (b=true → skip j false<cost source j b w) := by
  cases b
  · exact ⟨Nat.le_add_right _ _,by intro h;contradiction⟩
  have a : ∀ i : Fin source.size,0<body (source.rules i) := by decide +kernel
  have f : 2^(j+1)<2^(Queue.limit (j+3) w) := by
    have q := Nat.pow_le_pow_right (by decide : 0<2)
      (by unfold Queue.limit;omega : j+2≤Queue.limit (j+3) w)
    rw [Nat.pow_succ 2 (j+1)] at q
    have z := Nat.two_pow_pos (j+1)
    omega
  have h := Nat.le_mul_of_pos_right (2^(Queue.limit (j+3) w)) (a (Queue.phase source j))
  rw [cost,production,if_pos rfl,skip,skip,if_pos rfl,if_neg (by decide)]
  omega

variable (u : Word)

theorem takes (i : Nat) (g : i<third u) :
    ∃ b w, tape u i=b::w ∧ sample u i=b ∧
      tape u (i+1)=w++production source (3*i) b ∧
      elapsed source (load u) i+cost source (3*i) b w=elapsed source (load u) (i+1) := by
  have h : live source (load u) i := fun j l => throughout u _ (by omega)
  have f : live source (load u) (i+1) := fun j l => throughout u _ (by omega)
  obtain ⟨v,r⟩ := Focus.Path.reaches h
  have e := throughout u i g
  obtain ⟨b,w,l⟩ : ∃ b w,state source (load u) i=Focus.cfg source (3*i) (b::w) := by
    cases z : state source (load u) i with
    | mk j a =>
      rw [z] at v e
      cases a
      · exact False.elim (e rfl)
      exact ⟨_,_,by rw [Focus.cfg,←v]⟩
  have p : tape u i=b::w := congrArg CTS.Config.tape l
  have t : tape u (i+1)=w++production source (3*i) b := by
    change (state source (load u) (i+1)).tape=_
    rw [Focus.Path.successor,l,Focus.step];rfl
  refine ⟨b,w,p,?_,t,?_⟩
  · rw [Bool.eq_iff_iff,sampleBit u i g,p];simp
  have a := (Focus.Path.reaches f).2
  rw [l] at r
  rw [Focus.Path.successor,l,Focus.step,show 3*(i+1)=3*i+3 by omega] at a
  change launch 0 (load u)+elapsed source (load u) i=launch (3*i) (b::w) at r
  change launch 0 (load u)+elapsed source (load u) (i+1)=
    launch (3*i+3) (w++production source (3*i) b) at a
  rw [←(crossed ..).2,←r] at a
  omega

theorem schedule (i : Nat) (g : i<third u) :
    moment u i<q.P*stamp u i ∧ q.P*stamp u i≤moment u (i+1) ∧
    (sample u i=true → q.P*stamp u i<moment u (i+1)) := by
  obtain ⟨b,w,_,a,_,e⟩ := takes u i g
  obtain ⟨v,l⟩ := costBound (3*i) b w
  have z := Queue.positive (3*i) false
  unfold stamp moment
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) positive,
    Nat.mul_le_mul_left _ (by omega),fun h =>
      Nat.mul_lt_mul_of_pos_left (by have := l (a.symm.trans h);omega) positive⟩

theorem prior (i : Nat) (l : i≤third u) : moment u i≤moment u (third u) := by
  have h (d : Nat) (b : i+d≤third u) : moment u i≤moment u (i+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      obtain ⟨p,r,_⟩ := schedule u (i+d) (by omega)
      exact Nat.le_trans (ih (by omega)) (Nat.le_trans (Nat.le_of_lt p) r)
  simpa only [Nat.add_sub_of_le l] using h (third u-i) (by omega)

theorem written (i : Nat) (b : i<(printed u).length) :
    let j := finish u.length+i
    let v := (printed u)[i]?.getD false
    sample u j=v ∧ tape u (j+1)=(tape u j).tail++production source (3*j) v ∧
    q.P*stamp u j≤depth u.length := by
  let j := finish u.length+i
  have h : j<third u := by unfold third j;omega
  obtain ⟨d,w,z,r,e,_⟩ := takes u j h
  refine ⟨head u i b,?_,Nat.le_trans (schedule u j h).2.1
    (Nat.le_trans (prior u _ h) (enough u))⟩
  change tape u (j+1)=(tape u j).tail++production source (3*j) _
  rw [e,z,←head u i b,show sample u (finish u.length+i)=d from r];rfl

end Rule30.Coupler.Corridor.Bobbin
