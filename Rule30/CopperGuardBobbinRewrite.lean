import Rule30.CopperGuardBobbinSweep

/-!
A full physical parse on both sides of both five-command
consumptions, for each record of the loaded input. No command
or record is selected using the outcome.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open ForwardLoom.Bobbin.Logic (bit)

def page (w : Word) := records (front w.length) (tail w.length) w
def offset2 (w : Word) (i : Nat) := cut (N w.length)+5*i
def View (w : Word) (i : Nat) (v : Word) := Reads w i i v
def Rewritten (w : Word) (i : Nat) (b : Bool) :=
  ∃ u v,
    View w (5*i) (bit b++u) ∧ View w (5*(i+1)) (u++bit (!b)) ∧
    View w (offset2 w i) (bit (!b)++v) ∧ View w (offset2 w (i+1)) (v++out b)

theorem pageSize (w : Word) : (page w).length=N w.length := by
  rw [page,extent,length]

theorem pair (w u v : Word) (h : page w=u++v) :
    tape w (5*u.length)=load v++born u ∧
    tape w (offset2 w u.length)=born v++printed u := by
  have e := pageSize w
  rw [h] at e
  change line source (load (page w)) _=_ ∧ line source (load (page w)) _=_
  rw [h,offset2,←e]
  exact ⟨first u v,nextSweep u v⟩

theorem sees (w : Word) (i : Nat) (v : Word) (e : tape w i=v) (l : i≤S w.length) :
    View w i v := by
  rw [←e]
  exact full w i (by unfold S finish at *;omega)

theorem rewrite (w u v : Word) (b : Bool) (h : page w=u++b::v) :
    Rewritten w u.length b := by
  have e := pageSize w
  rw [h,List.length_append,List.length_cons] at e
  obtain ⟨p,q⟩ := pair w u (b::v) h
  obtain ⟨r,s⟩ := pair w (u++[b]) v (by rw [h,List.append_assoc];rfl)
  have a : load (b::v)=bit b++load v := by rw [load,List.flatMap_cons,List.append_assoc];rfl
  rw [a,List.append_assoc] at p
  rw [bornHead,List.append_assoc] at q
  rw [List.length_append,show [b].length=1 from rfl,bornEnd,←List.append_assoc] at r
  rw [List.length_append,show [b].length=1 from rfl,printedEnd,←List.append_assoc] at s
  refine ⟨_,_,sees w _ _ p ?_,sees w _ _ r ?_,sees w _ _ q ?_,sees w _ _ s ?_⟩ <;>
    unfold S K <;> first | omega | (unfold offset2 cut;omega)

def hand (w : Word) := blocks (zeros (front w.length)++w)
def reserve (m : Nat) := blocks (zeros (tail m))++zeros 3
def renewal (w : Word) := offset2 w (hand w).length

theorem layout (w : Word) : page w=hand w++reserve w.length := by
  simp only [page,records,pad,hand,reserve,blocks,List.flatMap_append,List.append_assoc]

theorem contents (w : Word) : tape w (renewal w)=born (reserve w.length)++printed (hand w) :=
  (pair w _ _ (layout w)).2

theorem space (w : Word) :
    (hand w).length+(reserve w.length).length=N w.length ∧
    20*w.length+13≤(reserve w.length).length := by
  refine ⟨by rw [←List.length_append,←layout,pageSize],?_⟩
  rw [reserve,List.length_append,size,zeros,List.length_replicate,zeros,List.length_replicate]
  unfold tail
  omega

end Rule30.Copper.GuardBobbin
