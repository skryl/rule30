import Rule30.TrackQuorumDenseWitness

/-! Arbitrary adaptive one-site readers. At every finite transcript
the policy may report or request any absolute tick, in any order.
Even an unlimited number of exceptions below a fixed cutoff does not
make one sample per branch ray sufficient. -/
namespace Rule30.TrackQuorum.Dense
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

abbrev Policy := Word → Option Nat

inductive Reports (f : Nat → Bool) (r : Policy) : Word → List Nat → Prop where
  | report {u} : r u=none → Reports f r u []
  | ask {u t rest} : r u=some t →
      Reports f r (u++[f t]) rest → Reports f r u (t::rest)

def Correct (p : CTS.Program) (r : Policy) :=
  ∀w,(∃times,Reports (transcript p w) r [] times) ↔
    Halts CTS.next CTS.halted (CTS.initial p w)

variable {p : CTS.Program} {w u : Word} {r : Policy} {times : List Nat} {t : Nat}
variable {f g : Nat → Bool}

theorem replay (h : Reports f r u times) (a : ∀t,t∈times → g t=f t) :
    Reports g r u times := by
  induction h with
  | report s => exact .report s
  | @ask u t rest s _ ih =>
    apply Reports.ask s
    rw [a t (by simp)]
    exact ih (fun _ l => a _ (.tail _ l))

theorem asked (h : Reports f r u times) (a : t∈times) :
    ∃v,r v=some t := by
  induction h with
  | report s => contradiction
  | ask e _ ih =>
    rw [List.mem_cons] at a
    rcases a with rfl|a
    · exact ⟨_,e⟩
    exact ih a

theorem necessary (h : Style p) (a : Correct p r)
    (g : Reports (transcript p w) r [] times) :
    ∃t,t∈times ∧ stamp p w.length≤t ∧ ∀j,t≠date p (3*j+1) := by
  let I := {t : Nat // t∈times}
  let F := fun b : I → Bool => ∃f : Nat → Bool, Reports f r [] times ∧ ∀i : I,f i.val=b i
  have safe (v : Word) (d : F (fun i => transcript p v i.val)) :
      Halts CTS.next CTS.halted (CTS.initial p v) := by
    obtain ⟨f,y,e⟩ := d
    exact (a v).mp ⟨_,replay y (fun t l => (e ⟨t,l⟩).symm)⟩
  have upper (v : List Nat) : ∀t,t∈v → t≤v.sum := by
    induction v with
    | nil => simp
    | cons b v ih =>
      intro t z
      rw [List.mem_cons] at z
      rw [List.sum_cons]
      rcases z with rfl|z
      · omega
      have := ih t z
      omega
  obtain ⟨i,b,d⟩ := fixedSite (w:=w) h (fun i : I => i.val) F times.sum
    (fun i => upper times _ i.property) ⟨_,g,fun _ => rfl⟩ safe
  exact ⟨i.val,i.property,b,d⟩

theorem zeros (p : CTS.Program) (n : Nat) :
    Halts CTS.next CTS.halted (CTS.initial p (List.replicate n false)) := by
  suffices ∀i : Fin p.size,CTS.halted (iterateSource CTS.next
      (⟨i,List.replicate n false⟩ : CTS.Config p) n) from ⟨n,this _⟩
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro i
    rw [iterateSource,CTS.next,List.replicate_succ]
    exact ih _

theorem unbounded (h : Style p) (a : Correct p r) (L : Nat) :
    ∃w times t,Reports (transcript p w) r [] times ∧ t∈times ∧ L<t ∧
      ∀j,t≠date p (3*j+1) := by
  obtain ⟨times,g⟩ := (a _).mpr (zeros p L)
  obtain ⟨t,b,c,d⟩ := necessary h a g
  rw [List.length_replicate,stamp] at c
  have v := signed p (3*L+2)
  have y := TrackQuorum.bound p (3*L+2)
  unfold tap at v
  exact ⟨_,_,t,g,b,by omega,d⟩

theorem impossible (h : Style p) (L : Nat)
    (only : ∀v t,r v=some t → L<t → ∃j,t=date p (3*j+1)) :
    ¬Correct p r := by
  intro a
  obtain ⟨_,_,_,g,v,l,f⟩ := unbounded h a L
  obtain ⟨u,e⟩ := asked g v
  obtain ⟨j,x⟩ := only u _ e l
  exact f j x

theorem noFixed (L : Nat)
    (only : ∀v t,r v=some t → L<t → ∃j,t=date Track.Fixed.source (3*j+1)) :
    ¬Correct Track.Fixed.source r := impossible fixed L only

theorem noTwin (L : Nat)
    (only : ∀v t,r v=some t → L<t → ∃j,t=date Track.Twin.Fixed.program (3*j+1)) :
    ¬Correct Track.Twin.Fixed.program r := impossible twin L only

end Rule30.TrackQuorum.Dense
