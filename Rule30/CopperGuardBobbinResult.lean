import Rule30.CopperGuardBobbinWrites

/-!
The carrier, computation and detector on the same physical row.
The full moving movie launched at command S is the same on both
branches when aligned by launch. The late arrival, rather than
a different S bit, is what allows one common contact to veto.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)

variable (w : Word)

theorem leadingZero : ∃ v, tape w (S w.length)=false::v := by
  have a : 0<front w.length := by have := delay w.length;omega
  have e : zeros (front w.length)=false::zeros (front w.length-1) := by
    conv => lhs;rw [show front w.length=front w.length-1+1 by omega]
    exact List.replicate_succ
  rw [sent,records,pad,e,List.cons_append,List.cons_append,blocks,List.flatMap_cons]
  exact ⟨_,rfl⟩

theorem movie (d : Nat) :
    (rig w.length).sample (code w) (S w.length) d=
      (!(rig w.length).reference (S w.length) d) := by
  obtain ⟨u,e⟩ := leadingZero w
  have l := early w (S w.length) (by unfold S finish;omega)
  exact ((rig w.length).movie (code w) (S w.length) l
    (Nat.le_refl _) false u e d).trans (by simp)

theorem literal :
    (rig w.length).sample (code w) (S w.length) 0=false := by
  have a : (rig w.length).reference (S w.length) 0=true := (rig w.length).oriented
  rw [movie,a];rfl

theorem aligned (v : Word) (h : v.length=w.length) (d : Nat) :
    (rig w.length).sample (code w) (S w.length) d=
      (rig v.length).sample (code v) (S v.length) d := by rw [movie,movie,h]

theorem separates :
    tickAt w (S w.length)≤T w.length ↔ true∉w := by
  constructor
  · intro l h
    have a := postponed w h
    have b : T w.length≤(rig w.length).due := by rw [Rail.afterContact,T];omega
    omega
  exact fun h => (during w h).1

theorem result :
    let m := w.length
    let r := rig m
    let x := encoding.row w
    simulation.Rel (start w) x ∧
    (Watched.alarm.eventually x ↔ Halts CTS.next CTS.halted (start w)) ∧
    (Watched.alarm.eventually x ↔ true∉w) ∧
    tickAt w (renewal w)<T m ∧
    View w (renewal w) (born (reserve m)++printed (hand w)) ∧
    r.sample (code w) (S m) 0=false ∧
    (true∉w → tickAt w (S m)≤T m ∧ T m<tickAt w (S m+2) ∧
      r.sample (code w) (S m) (lag m)=false ∧
      Reads w (finish (N m)) (finish (N m)) [] ∧
      tickAt w (finish (N m))<r.due ∧ Watched.Control.First x r.due) ∧
    (true∈w → r.due<tickAt w (S m) ∧ ∀ t, ¬Watched.alarm.fires (run x t)) := by
  refine ⟨begins w,(correct w).symm,(correct w).symm.trans (empties w),
    renewed w,sees w _ _ (contents w) (Nat.le_of_lt (fresh w)),literal w,?_,?_⟩
  · intro h
    obtain ⟨a,_,b,c⟩ := exhaustedAt w h
    exact ⟨(during w h).1,(during w h).2,carried w h,a,b,by rw [installed];exact c⟩
  intro h
  exact ⟨postponed w h,by rw [installed];exact quietForever w h⟩

end Rule30.Copper.GuardBobbin
