import Rule30.TrackSpoolCrossRun
import Rule30.DoubleRelayBobbinTrackShape

/-! The literal eight-rule source, with an arbitrary payload P.
Write the nonzero initial length as 2^h times (2t+1). There are
h+1 thinnings, then a substitution. Neither the active addresses
nor the first two cursor changes depend on any input bit. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Config (P : Word) := CTS.Config (Track.Shape.table P)
def text (P : Word) (p y : Bool) (w : Word) :=
  if y then Weave.middle (w.flatMap ((Track.machine P).compile.write p)) else Weave.input w
def config (P : Word) (p y : Bool) (w : Word) : Config P :=
  ⟨Weave.slot p,text P p y w⟩
def source (P w : Word) : Config P := Weave.start (Track.machine P).compile (false,w)
def round (P w : Word) (k : Nat) := (Track.machine P).state (false,w) k

def full (h t : Nat) := 2^h*(2*t+1)
def count (t : Nat) := (t+1)/2
def phase (t : Nat) := decide ((t+1)%2=0)
def input (w : Word) (i : Nat) := w[i]?.getD false
def pick (h i : Nat) := 2^h*(4*i+2)
def select (h t : Nat) (w : Word) := List.ofFn fun i : Fin (count t) => input w (pick h i)
def width (h t k : Nat) := if k=h+1 then t+1 else full (h-k) t
def tape (h t k : Nat) (w : Word) :=
  List.ofFn fun i : Fin (width h t k) => input w (2^k*i)

variable {P w v : Word} {h t i k : Nat}

theorem epoch (P w : Word) (k : Nat) (y : Bool) :
    Code.epoch (source P w) (2*k+y.toNat)=
      config P (round P w k).1 y (round P w k).2 := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,source,Weave.at_round,Weave.Machine.simulated];rfl
  rw [Bool.toNat_true,Code.epoch,source,Weave.at_round,Weave.Machine.simulated,Weave.first];rfl

theorem pickInside (h : Nat) (l : i<count t) : pick h i<full h t := by
  unfold count at l
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem addresses (a : k≤h+1) (l : i<width h t k) : 2^k*i<full h t := by
  by_cases e : k=h+1
  · rw [width,if_pos e] at l
    rw [e,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  rw [width,if_neg e] at l
  have g := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos k)
  rw [full,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)] at g
  exact g

theorem early (P : Word) (l : w.length=full h t) (a : k≤h+1) :
    round P w k=(decide (k=h+1),tape h t k w) := by
  have g : ∃u : Word,round P w k=(decide (k=h+1),u) ∧ u.length=width h t k ∧
      ∀i : Nat,u[i]?=w[2^k*i]? := by
    by_cases e : k=h+1
    · obtain ⟨u,f,z,p⟩ := Track.down P w h (2*t+1) l
      refine ⟨Track.thin u,?_,?_,?_⟩
      · rw [round,e,Weave.Machine.state,f,Track.halve,z,decide_eq_true (by omega),
          decide_eq_true rfl]
      · rw [width,if_pos e,Track.thin_length,z];omega
      intro i
      rw [Track.thin_at,p,e,Nat.pow_succ,Nat.mul_assoc]
    have x : w.length=2^k*width h t k := by
      rw [l,width,if_neg e,full,full,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [decide_eq_false e]
    exact Track.down _ _ _ _ x
  obtain ⟨u,f,z,p⟩ := g
  rw [f]
  congr 1
  apply List.ext_getElem (by rw [tape,List.length_ofFn,z])
  intro i a _
  simp only [tape,List.getElem_ofFn,input,←p,List.getElem?_eq_getElem a,Option.getD_some]

theorem chosen (h t : Nat) (w : Word) :
    Track.thin (tape h t (h+1) w).tail=select h t w := by
  have e : width h t (h+1)=t+1 := by rw [width,if_pos rfl]
  apply List.ext_getElem
  · rw [Track.thin_length,List.length_tail,tape,List.length_ofFn,e,select,List.length_ofFn,
      Nat.add_sub_cancel];rfl
  intro i a _
  have g := Track.thin_tail (tape h t (h+1) w) i
  rw [List.getElem?_eq_getElem a] at g
  rw [Track.thin_length,List.length_tail,tape,List.length_ofFn,e] at a
  have k : 2*i+1<width h t (h+1) := by rw [e];omega
  have x : (tape h t (h+1) w)[2*i+1]?=some (input w (2^(h+1)*(2*i+1))) := by
    rw [tape,List.getElem?_ofFn,dif_pos k]
  rw [x] at g
  rw [Option.some.inj g]
  simp only [select,List.getElem_ofFn,pick,Nat.pow_succ,Nat.mul_assoc]
  rw [show 2*(2*i+1)=4*i+2 by omega]

theorem expansion (P : Word) (l : w.length=full h t) :
    round P w (h+2)=(phase t,(select h t w).flatMap (Track.emit P)) := by
  change (Track.machine P).turn (round P w (h+1))=_
  rw [early P l (Nat.le_refl _),decide_eq_true rfl,Track.substitute,chosen]
  have e : (tape h t (h+1) w).length=t+1 := by rw [tape,List.length_ofFn,width,if_pos rfl]
  rw [e];rfl

end Rule30.TrackSpool.Switch
