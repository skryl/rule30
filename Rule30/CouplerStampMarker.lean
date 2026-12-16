import Rule30.CouplerStamp

/-! The header beginning is recognizable on the aligned grid. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)

private theorem zeros (Q : Word) (m r : Nat) (l : m<Q.length)
    (h : 4≤r) (e : r≤6) : (fields Q)[8*m+r]?=some false := by
  induction m generalizing Q with
  | zero =>
    cases Q with
    | nil => contradiction
    | cons b q =>
      rcases (show r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl <;> rfl
  | succ m ih =>
    cases Q with
    | nil => contradiction
    | cons b q =>
      rw [fields,List.flatMap_cons,List.append_assoc,
        List.getElem?_append_right (by rw [Track.Shape.bit_length];omega),
        Track.Shape.bit_length,show 8*(m+1)+r-8=8*m+r by omega]
      exact ih q (by simp at l;omega)

private theorem sparse (Q : Word) (k r : Nat) (l : 7≤k) (b : k≤Q.length)
    (e : r≤2) :
    (padded (leader ++ fields Q))[8*k+1+r]?=some false := by
  have a : leader.length=52 := rfl
  have y : fields Q=(Q.flatMap Track.Shape.bit ++ tail) := rfl
  have u : 8*k+r<(leader ++ fields Q).length := by
    rw [List.length_append,y,List.length_append,payload_length]
    omega
  rw [padded,show 8*k+1+r=8*k+r+1 by omega,List.getElem?_cons_succ,
    List.getElem?_append_left u,List.getElem?_append_right (by omega),a,
    show 8*k+r-52=8*(k-7)+(4+r) by omega]
  exact zeros Q _ _ (by omega) (by omega) (by omega)

def Marker (x : Row) (i : Int) := x i=true ∧ x (i+1)=true ∧ x (i+3)=true

theorem seen (Q : Word) : Marker (yard Q) 0 := by
  change yard Q ↑(0:Nat)=true ∧ yard Q ↑(1:Nat)=true ∧ yard Q ↑(3:Nat)=true
  rw [front _ _ (by decide),front _ _ (by decide),front _ _ (by decide)]
  exact ⟨rfl,rfl,rfl⟩

private theorem rejects : ∀i : Fin 7,0<i.val →
    on leader (8*i.val)=true → on leader (8*i.val+1)=true →
    8*i.val+3≤49 ∧ on leader (8*i.val+3)=false := by decide +kernel

theorem unique (Q : Word) (k : Nat) (l : k≤Q.length)
    (h : Marker (yard Q) (8*↑k)) : k=0 := by
  by_cases b : k=0
  · exact b
  unfold Marker at h
  rw [show (8*↑k+3:Int)=↑(8*k+3:Nat) by omega,
    show (8*↑k+1:Int)=↑(8*k+1:Nat) by omega,
    show (8*↑k:Int)=↑(8*k:Nat) by omega] at h
  obtain ⟨u,v,w⟩ := h
  by_cases y : k<7
  · rw [front _ _ (by omega)] at u v
    obtain ⟨q,e⟩ := rejects ⟨k,y⟩ (by dsimp only;omega) u v
    rw [front _ _ q,e] at w
    contradiction
  rw [value _ _ (by omega),on,sparse _ _ 1 (by omega) l (by decide),
    sparse _ _ 2 (by omega) l (by decide)] at v
  have a := sparse Q k 0 (by omega) l (by decide)
  rw [Nat.add_zero] at a
  rw [a] at v
  contradiction

end Rule30.Coupler.Stamp
