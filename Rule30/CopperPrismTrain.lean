import Rule30.CopperPrismStream

/-! After any mark, every desired length of consecutive successful appointments occurs arbitrarily late. The guard copies are produced by the live stream itself. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open Siren (train)
variable (p : Target) (w : Word)

theorem pass (u v : Tape) (j : Nat) (h : stream p w j=u++v) :
    ∃ z, stream p w (j+u.length)=v++z := by
  induction u generalizing j v with
  | nil => exact ⟨[],by simpa using h⟩
  | cons a u ih =>
    have e : stream p w (j+1)=u++(v++Siren.write p j a) := by
      rw [stream,h,List.cons_append,pop,List.append_assoc]
    obtain ⟨z,f⟩ := ih _ _ e
    exact ⟨Siren.write p j a++z,by rw [List.length_cons,show j+(u.length+1)=j+1+u.length by omega,
      f,List.append_assoc]⟩

theorem expand (n j : Nat) (u : Tape) (h : stream p w j=train n++u) :
    stream p w (j+n)=u++train (2*n) := by
  induction n generalizing j u with
  | zero => simpa [train] using h
  | succ n ih =>
    rw [Siren.more,List.cons_append] at h
    have z : stream p w (j+1)=train n++(u++[none,none]) := by
      rw [stream,h,pop,Siren.write,List.append_assoc]
    rw [show j+(n+1)=j+1+n by omega,ih _ _ z,List.append_assoc,
      show 2*(n+1)=2*n+1+1 by omega,Siren.more,Siren.more]
    rfl

theorem regenerate (n j : Nat) (u : Tape) (h : stream p w j=train n++u) :
    ∃z, stream p w (j+n+u.length)=train (2*n)++z :=
  pass p w u _ _ (expand p w n j u h)

theorem growth (yes : Yes p w) (n : Nat) :
    ∃ j≥n, ∃u, stream p w j=train (2^n)++u := by
  induction n with
  | zero =>
    obtain ⟨i,h⟩ := yes
    have f : none∈stream p w (i+1) := (reserved p w _).mpr ⟨i,by omega,h⟩
    obtain ⟨u,v,e⟩ := List.append_of_mem f
    obtain ⟨z,g⟩ := pass p w u (none::v) _ e
    exact ⟨_,Nat.zero_le _,v++z,g⟩
  | succ n ih =>
    obtain ⟨j,l,u,h⟩ := ih
    obtain ⟨z,g⟩ := regenerate p w _ _ _ h
    have := Nat.two_pow_pos n
    rw [Nat.pow_succ']
    exact ⟨j+2^n+u.length,by omega,z,g⟩

theorem consecutive (yes : Yes p w) (floor length : Nat) :
    ∃j≥floor, ∀i<length, Mark p w (j+i) := by
  obtain ⟨j,l,u,h⟩ := growth p w yes (floor+length)
  refine ⟨j,by omega,?_⟩
  intro i v
  let m := 2^(floor+length)
  have z : floor+length<m := Nat.lt_two_pow_self
  have g : train m=train i++train (m-i) := by
    rw [train,train,train,List.replicate_append_replicate,Nat.add_sub_of_le (by omega)]
  change stream p w j=train m++u at h
  rw [g,List.append_assoc] at h
  have e := expand p w i j _ h
  rw [show m-i=m-i-1+1 by omega,Siren.more,List.cons_append,List.cons_append] at e
  exact ⟨_,e⟩

end Rule30.Copper.Prism
