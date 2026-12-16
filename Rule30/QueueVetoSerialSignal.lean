import Rule30.QueueVetoSerialDate

/-! The two-column test throughout a complete selected window.
A single diagnostic at the actual moving contact reverses the
stationary Vane test. The intervening gaps are not certified. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
open TagRelay.Apex.Beacon.Long (length)

def finish (s H : Nat) := s+deadline H+Chorus.lag+length count

structure Record (x : Row) (s H : Nat) (P : Prop) : Prop where
  raw : run x (s+1) (site H)=true ↔ P
  testAt : ∀dense t,t≤deadline H-11 →
    (Chorus.matchAt (run x s) dense t ↔ P ∧ t=deadline H-11)
  blocked : ∀dense,test count dense (veto x (s+1) (site H)) (deadline H-1+Chorus.lag) ↔ ¬P

variable {x y : Row} {s H L : Nat} {P : Prop}

theorem record (h : 1≤H) (raw : run x (s+1) (site H)=true ↔ P) :
    Record (prepare x s H) s H P := by
  have b := wire (run x s) H h
  rw [←run_add] at b
  have g : Chorus.Wire (base (run x s) H) H 1 P := ⟨b.slot,b.port,b.active.trans raw⟩
  refine ⟨by rw [captured x s H h,raw],?_,?_⟩
  · intro dense t l
    rw [loaded x s H h,face]
    rcases Nat.eq_or_lt_of_le l with rfl|e
    · rw [g.input.initial];simp
    exact iff_of_false (g.input.noEarly _ _ (by omega)) (by omega)
  intro dense
  have v := g.reversed dense 0
  rw [Nat.add_zero,Chorus.intervened] at v
  have e : veto (prepare x s H) (s+1) (site H)=veto (face (run x s) H) 1 (site H) := by
    funext i
    simp only [veto,run_add _ s,loaded x s H h]
  rw [e,face,site,v]
  exact and_iff_left ⟨0,rfl⟩

def Preserves (x y : Row) (L : Nat) := ∀i≥-884-(L:Int),x i=y i

namespace Preserves

theorem refl (x : Row) (L : Nat) : Preserves x x L := fun _ _ => rfl

theorem shrink (h : Preserves x y L) (l : s≤L) : Preserves x y s :=
  fun i a => h _ (by omega)

theorem trans {z : Row} (h : Preserves x y L) (g : Preserves y z L) : Preserves x z L :=
  fun i a => (h i a).trans (g i a)

theorem later (h : Preserves x y L) (q : s+H≤L) : Preserves (run x s) (run y s) H := by
  intro i l
  have z := Ruler.same h s (i-↑s) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at z

theorem cell (h : Preserves x y L) (t : Nat) (l : t≤L) (i : Int) (e : -884≤i) :
    run x t i=run y t i :=
  (h.later (H:=0) (by omega)) i (by omega)

theorem testEq (h : Preserves x y L) (dense : Bool) (t : Nat) (l : t+length count≤L) :
    test count dense x t ↔ test count dense y t := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro v
  rw [h.cell _ (by omega) _ (by decide)]

theorem copy (h : Preserves x y (finish s H)) (g : Record y s H P) : Record x s H P := by
  have d : 11≤deadline H := by unfold deadline;omega
  have a : 0<site H := by rw [height];omega
  have l : s+1≤finish s H := by unfold finish;omega
  refine ⟨by rw [h.cell _ l _ (by omega),g.raw],?_,?_⟩
  · intro dense t b
    rw [←g.testAt dense t b]
    have e := h.later (s:=s) (H:=deadline H+Chorus.lag+length count) (by unfold finish;omega)
    rw [Chorus.matchAt,Chorus.matchAt,e.cell _ (by omega) _ (by decide),
      e.cell _ (by omega) _ (by decide),e.testEq _ _ (by omega)]
  intro dense
  let M := deadline H-1+Chorus.lag+length count
  have eq : Preserves (veto x (s+1) (site H)) (veto y (s+1) (site H)) M := by
    intro i u
    have z := h.later (s:=s+1) (H:=M) (by unfold M finish;omega)
    rw [veto,veto,z i u]
  rw [eq.testEq _ _ (by unfold M;omega),g.blocked]

end Preserves

end Rule30.QueueVeto.Serial
