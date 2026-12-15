import Rule30.ForwardRhythm

/-!
Split one ordinary rear interval into two returns. Each handoff
preserves the displacement used by the next interval. Role swaps
are internal. The new controller exposes two sampling instants
without an extra walker, position test or gate on the writer.
-/
namespace Rule30.ForwardBeat
open Rotor.Front.Pair.Compass
open Queue (budget data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (scale)
open ForwardLocal (now total rate)
open ForwardRhythm (Edge Track Bell Race race size rise Signal)

def Split (d : Nat) (z : Edge) (r s : Nat) (y : Int) :=
  ∃ u v w a b, Bell d z.stored (rise z.mode) u a ∧
    Race d 128 128 a v b ∧ Race d 128 128 b w y ∧
    now d z.port.pose+budget d (u+v)=r ∧ now d z.port.pose+budget d (u+v+w)=s

variable {p : Program} {d O n r s t u : Nat} {z : Edge} {w : Word} {x y : Int}

theorem Split.unique (f : Split d z r s x) (g : Split d z t u y) :
    r=t ∧ s=u ∧ x=y := by
  obtain ⟨_,_,_,_,_,a,b,c,rfl,rfl⟩ := f
  obtain ⟨_,_,_,_,_,a',b',c',rfl,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := a.unique a'
  obtain ⟨rfl,rfl⟩ := b.unique b'
  obtain ⟨rfl,rfl⟩ := c.unique c'
  exact ⟨rfl,rfl,rfl⟩

theorem half (d q : Nat) : Race d 128 128 (size d q) (4*q) (size d q) := by
  rw [show size d q=128*budget d (4*q) by rw [size,rate];omega]
  exact race _ _ _ _ (by decide)

theorem split (h : Track p O n w z) :
    ∃ r s, Split (data p).length z r s z.stored ∧
      budget (data p).length O+r=140*budget (data p).length (scale n w)+z.port.pose.lag ∧
      budget (data p).length O+s=144*budget (data p).length (scale n w)+z.port.pose.lag ∧
      Signal (data p).length z 1 s := by
  let q := scale n w
  let d := (data p).length
  obtain ⟨_,⟨u,a,b,rfl⟩,t⟩ := h.signal 0
  have m := ForwardRhythm.bell d q (rise z.mode)
  rw [←h.clock] at m
  obtain rfl := (b.unique m).2
  have k := half d q
  rw [←h.clock] at k
  refine ⟨_,_,⟨u,_,_,_,_,b,k,k,rfl,rfl⟩,?_,?_,?_⟩
  · rw [ForwardDuet.times,rate _ 4]
    unfold q
    omega
  · rw [ForwardDuet.times,ForwardDuet.times,rate _ 4]
    unfold q
    omega
  obtain ⟨s,c,v⟩ := h.signal 1
  have e : now d z.port.pose+budget d (u+4*q+4*q)=s := by
    rw [ForwardDuet.times,ForwardDuet.times,rate _ 4]
    unfold d q
    omega
  rw [e]
  exact c

end Rule30.ForwardBeat
