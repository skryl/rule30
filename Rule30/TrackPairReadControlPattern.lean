import Rule30.TrackPairReadControlWalk

/-! Five observations recognize the velocity-one event for either
Rule 30 or a right shift. The predicate receives no time or velocity. -/
namespace Rule30.TrackPairRead.Control.Walk
open Rotor.Front.Pair.Compass
open Queue (stop)
open Pulse (Word)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 1800000

def pattern (x y : Row) (a b : Int) :=
  x a=true ∧ x (a+1)=false ∧ x (a+2)=false ∧ y b=true ∧ y (b+1)=false

def alarm (p : CTS.Program) (X : Nat → Row) (t : Nat) :=
  pattern (X t) (X (t+1)) (whereAt p t) (whereAt p (t+1))

def lamp (p : CTS.Program) (X : Nat → Row) (t : Nat) :=
  X t (whereAt p t)=true ∧ whereAt p (t+1)=whereAt p t+1

theorem forces {x y : Row} {a b : Int} (m : a≤b ∧ b≤a+2)
    (h : y=step x ∨ y=drift x 1) (s : pattern x y a b) : b=a+1 := by
  obtain ⟨c,d,e,f,g⟩ := s
  have l : a+1-1=a := by omega
  have r : a+2-1=a+1 := by omega
  have k : a+2+1-1=a+2 := by omega
  by_cases z : b=a
  · subst b
    rcases h with rfl|rfl <;>
      simp [step,localRule,drift,l,c,d,e,show a+1+1=a+2 by omega] at g
  by_cases z : b=a+2
  · subst b
    rcases h with rfl|rfl
    · cases b : x (a+2+1) <;> simp [step,localRule,r,k,d,e,b] at f g
    simp [drift,r,d] at f
  omega

variable (p : CTS.Program) (w : Word)

def edge (t : Nat) : Int := site p (Queue.body w)+t

structure Sound (X : Nat → Row) : Prop where
  motion : ∀t,X (t+1)=step (X t) ∨ X (t+1)=drift (X t) 1
  dark : ∀t,X t (stop p+1+t)=false
  right : ∀t,X t (edge p w t)=true ∧ ∀i,edge p w t<i → X t i=false
  select : ∀e a,target p e=some a → X (mid p e) (site p a+↑(mid p e))=true →
    Queue.body w=a

theorem cursor {e a : Nat} (h : target p e=some a) :
    whereAt p (mid p e)=site p a+↑(mid p e) := by
  rw [whereAt,heightAt,center,level,width,h]
  simp only [Nat.sub_self,Nat.sub_eq_zero_of_le (Nat.le_succ _),Nat.add_zero,Nat.sub_zero]
  unfold site
  omega

theorem correct {X : Nat → Row} (s : Sound p w X) (t : Nat) :
    alarm p X t ↔ t=mid p (cycle p t) ∧ target p (cycle p t)=some (Queue.body w) := by
  constructor
  · intro b
    have h := b.1
    have v := forces (motion p t) (s.motion t) b
    have r : 0<heightAt p t := by
      by_cases d : heightAt p t=0
      · rw [whereAt,d,Int.natCast_zero,Int.sub_zero,s.dark] at h;contradiction
      omega
    have g := (pause r).mp v
    refine ⟨g,?_⟩
    cases k : target p (cycle p t) with
    | none =>
      rw [heightAt,level,width,k] at r
      simp at r
    | some a =>
      have c := cursor p k
      have d : whereAt p t=site p a+↑(mid p (cycle p t)) :=
        (congrArg (whereAt p) g).trans c
      have q : X (mid p (cycle p t)) (site p a+↑(mid p (cycle p t)))=true := by
        rw [←d,←g]
        exact h
      rw [s.select _ _ k q]
  rintro ⟨e,c⟩
  have r : 0<heightAt p t := by
    rw [heightAt,level,width,c,←e]
    simp [Nat.sub_eq_zero_of_le (Nat.le_succ t)]
  have a : whereAt p t=edge p w t := by
    have g := cursor p c
    rw [←e] at g
    exact g
  have b : whereAt p (t+1)=edge p w (t+1) := by
    rw [(pause r).mpr e,a]
    unfold edge
    omega
  rw [alarm,pattern,a,b]
  exact ⟨(s.right t).1,(s.right t).2 _ (by omega),(s.right t).2 _ (by omega),
    (s.right (t+1)).1,(s.right (t+1)).2 _ (by omega)⟩

end Rule30.TrackPairRead.Control.Walk
