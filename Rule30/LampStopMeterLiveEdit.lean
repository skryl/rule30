import Rule30.LampStopMeterLiveAll

/-!
A single intervention strictly east of site zero. The terminal cap is
unchanged. If the counterfactual misses the deadline, the alternating
western strip continues to prevent every later detector occurrence.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace Field.Machine.Finite.Beacon.Cap

def changed (x : Row) (M : Nat) (J : Int) (b : Bool) (t : Nat) : Row :=
  if t<M then run x t else run (Dispatch.set (run x M) J b) (t-M)

def hit (y : Nat → Bool) := ∃t,Dispatch.Window y t true

variable {x : Row} {M T t : Nat} {J j : Int} {b : Bool}

theorem same (x : Row) (M : Nat) (J : Int) (b : Bool) (l : t≤T) :
    Dispatch.diagnostic (close T x) M J b t=Dispatch.diagnostic x M J b t := by
  rw [Dispatch.diagnostic,Dispatch.diagnostic]
  split
  · exact untouched (by omega)
  apply light_cone
  intro j lo _
  rw [Dispatch.set,Dispatch.set,untouched (by omega)]

theorem west (x : Row) (M t : Nat) (b : Bool) (p : 0<J) (l : j≤0) :
    changed x M J b (t+1) j=Rule30.step (changed x M J b t) j := by
  rw [changed,changed]
  by_cases s : t<M
  · rw [if_pos s]
    by_cases r : t+1=M
    · subst M
      rw [if_neg (by omega),Nat.sub_self,run,Dispatch.set,if_neg (by omega)]
      rfl
    rw [if_pos (by omega : t+1<M),run]
  rw [if_neg (by omega),if_neg s,show t+1-M=t-M+1 by omega,run]

theorem origin (x : Row) (M : Nat) (J : Int) (b : Bool) (t : Nat) :
    changed x M J b t 0=Dispatch.diagnostic x M J b t := by
  rw [changed,Dispatch.diagnostic];split <;> rfl

theorem locked (w : West x) (p : 0<J) (v : 0<M) (a : beat 0 T=true)
    (h : ∀t≤T,Dispatch.diagnostic x M J b t=beat 0 t) (t : Nat) (l : j≤0) :
    changed (close T x) M J b t j=run (close T wallpaper) t j := by
  have d : Waits wallpaper T := fun s _ => by rw [passive];rfl
  induction t generalizing j with
  | zero =>
    rw [changed,if_pos v,run,run,close,close,w _ l]
  | succ t ih =>
    by_cases r : j=0 ∧ t+1≤T
    · obtain ⟨rfl,z⟩ := r
      rw [origin,same _ _ _ _ z,h _ z,untouched (by omega),passive]
      rfl
    rw [west _ _ _ _ p l,run,Rule30.step,Rule30.step,ih (by omega),ih l]
    by_cases g : j=0
    · subst j
      rw [held (fun _ _ => rfl) d (by rw [passive];exact a) (by omega : T≤t),localRule,localRule,
        Bool.true_or,Bool.true_or]
    rw [ih (by omega)]

theorem compare (w : West x) (p : 0<J) (v : 0<M) (a : T%30=22)
    (h : ∀t<T,Dispatch.diagnostic x M J b t=beat 0 t) :
    hit (Dispatch.diagnostic (close T x) M J b) ↔ Dispatch.diagnostic x M J b T=false := by
  have l : beat 0 T=true := by rw [beat,show (T+24*0)%30=22 by omega];decide
  constructor
  · intro g
    cases r : Dispatch.diagnostic x M J b T
    · rfl
    have d (s : Nat) (e : s≤T) : Dispatch.diagnostic x M J b s=beat 0 s := by
      by_cases q : s=T
      · rw [q,r,l]
      exact h _ (by omega)
    apply False.elim
    have u : run wallpaper T 0≠false := by rw [passive];change beat 0 T≠false;rw [l];decide
    apply u
    apply (test (x:=wallpaper) (fun _ _ => rfl) (fun _ _ => by rw [passive];rfl) a).mp
    obtain ⟨t,g⟩ := g
    refine ⟨t,?_⟩
    intro i
    rw [←locked w p v l d _ (by decide : (0:Int)≤0),origin]
    exact g i
  intro hT
  apply Exists.intro (T-7)
  intro i
  rw [same _ _ _ _ (by omega)]
  by_cases e : i.val=7
  · rw [e,show T-7+7=T by omega,hT];rfl
  rw [h _ (by omega),beat,show (T-7+i.val+24*0)%30=15+i.val by omega]
  have q : ∀j : Fin 7,(pattern 0).testBit (15+j.val)=(codeword true).testBit j.val := by
    decide +kernel
  exact q ⟨i,by omega⟩

end Field.Machine.Finite.Beacon.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
