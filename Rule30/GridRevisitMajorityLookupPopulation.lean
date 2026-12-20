import Rule30.GridRevisitMajorityLookupStationControl
import Rule30.GridRevisitMajorityLookupPins

/-!
Population-indexed table access. Every binary input occupies one initial cell. One update of the low digit admits exactly 26 conditional increments and advances the index by its original bit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Population

def votes (u : Input) : Input := fun i=>if i%27=0 then u (i/27) else false

def count : Nat → Input → Nat
  | 0,_ => 0
  | n+1,u => count n u + (u n).toNat

def code : Nat → List Op
  | 0 => []
  | n+1 => code n ++ [set] ++ List.replicate 26 odd

def shown (n : Nat) (u d e : Input) := board (code n) (n+1) (votes u) d e
def time (n j : Nat) := 201+4536*n+984*j

theorem length (n : Nat) : (code n).length=27*n := by
  induction n with
  | zero => rfl
  | succ n h => simp [code,h];omega

theorem bound (n : Nat) (u : Input) : count n u≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n h => rw [count];cases u n <;> simp <;> omega

theorem chain (h : Valid (code n ++ [set]) (votes u) (number k (u n))) (z : j≤26) :
    Valid (code n ++ [set] ++ List.replicate j odd) (votes u)
      (number (k+j*(u n).toNat) (u n)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have t : votes u (code n ++ [set] ++ List.replicate j odd).length=false := by
      simp only [votes,List.length_append,List.length_singleton,length,List.length_replicate]
      rw [if_neg (by omega)]
    have g := (ih (by omega)).patch odd false t trivial
    rw [(operations _ _).2.2.2.2,lowBit] at g
    rw [List.replicate_succ']
    rw [←List.append_assoc]
    rw [show number (k+(j+1)*(u n).toNat) (u n)=
        number (k+j*(u n).toNat) (u n)+2*(u n && !false).toNat by
      unfold number
      cases u n <;> simp <;> omega]
    exact g

theorem program (n : Nat) (u : Input) :
    ∃k, Valid (code n) (votes u) k ∧ k/2=26*count n u := by
  induction n with
  | zero => exact ⟨0,⟨trivial,rfl⟩,rfl⟩
  | succ n ih =>
    obtain ⟨k,r,e⟩ := ih
    have t : votes u (code n).length=u n := by rw [votes,length];simp
    have q := r.patch set (u n) t trivial
    rw [(laws _ _).1] at q
    refine ⟨_,chain (k:=k/2) q (Nat.le_refl 26),?_⟩
    rw [count]
    unfold number
    cases u n <;> simp <;> omega

theorem lookup (n : Nat) (u d e : Input) :
    let i:=count n u
    let x:=shown n u d e
    (∀j<i,passive x (time n j)) ∧ reply x (time n i) (d i) (e i) ∧
    ∀z,effect x (time n i) z (e i) := by
  obtain ⟨k,h,q⟩ := program n u
  have y (j : Nat) : time n j=date (code n) j := by unfold time date;rw [length];omega
  have l : 26*count n u=address (code n) (votes u) := by rw [address,h.2,q]
  have r := bound n u
  dsimp only [shown]
  rw [y]
  refine ⟨?_,selected h.1 _ _ (by omega) l,control h.1 _ _ (by omega) l⟩
  intro j f
  rw [y]
  exact earlier h.1 _ _ (by omega) (by omega)

end Population
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
