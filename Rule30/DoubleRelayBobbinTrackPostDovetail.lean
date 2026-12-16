import Rule30.DoubleRelayBobbinTrackPostDovetailRead

/-! On each assigned finite history an actual earlier high wrote the bit received on the stationary column. Fair service transfers permanently repeated source reports to an unbounded sequence of literal readings. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

variable {p : CTS.Program} {w : Word} {i : Nat}

def written (p : CTS.Program) (w : Word) (i j : Nat) (b : Bool) :=
  heads p w j=true ∧ j+(HiddenTile.Ivy.Fifo.line p w j).length≤i ∧
  (HiddenTile.Ivy.Fifo.table p j)[i-(j+(HiddenTile.Ivy.Fifo.line p w j).length)]?=some b

theorem origin (l : w.length≤i) {j : Nat} (q : j≤i) {b : Bool}
    (g : (HiddenTile.Ivy.Fifo.line p w j)[i-j]?=some b) :
    ∃m<j,written p w i m b := by
  induction j with
  | zero =>
    change w[i-0]?=some b at g
    rw [Nat.sub_zero,List.getElem?_eq_none l] at g
    contradiction
  | succ j ih =>
    rw [HiddenTile.Ivy.Fifo.tick] at g
    change (HiddenTile.Ivy.Fifo.takeOne _ (HiddenTile.Ivy.Fifo.line p w j))[i-(j+1)]?=some b at g
    cases u : HiddenTile.Ivy.Fifo.line p w j with
    | nil => rw [u] at g;simp [HiddenTile.Ivy.Fifo.takeOne] at g
    | cons x v =>
      rw [u] at g
      have early (e : v[i-(j+1)]?=some b) : ∃m<j+1,written p w i m b := by
        obtain ⟨m,r,s⟩ := ih (by omega) (by
          rw [u,show i-j=i-(j+1)+1 by omega,List.getElem?_cons_succ]
          exact e)
        exact ⟨m,by omega,s⟩
      cases x with
      | false => exact early g
      | true =>
        change (v++HiddenTile.Ivy.Fifo.table p j)[i-(j+1)]?=some b at g
        by_cases e : i-(j+1)<v.length
        · rw [List.getElem?_append_left e] at g
          exact early g
        rw [List.getElem?_append_right (by omega)] at g
        refine ⟨j,by omega,?_,?_,?_⟩
        · change (HiddenTile.Ivy.Fifo.line p w j).headD false=true
          rw [u];rfl
        · rw [u,List.length_cons];omega
        rw [u,List.length_cons,show i-(j+(v.length+1))=i-(j+1)-v.length by omega]
        exact g

theorem produced (h : Reader.Live p w) (l : w.length≤i) :
    ∃j<i,written p w i j (heads p w i) := by
  apply origin l (Nat.le_refl i)
  rw [Nat.sub_self]
  change (HiddenTile.Ivy.Fifo.line p w i)[0]?=some ((HiddenTile.Ivy.Fifo.line p w i).headD false)
  have g : HiddenTile.Ivy.Fifo.line p w i≠[] := h i
  cases e : HiddenTile.Ivy.Fifo.line p w i with
  | nil => exact False.elim (g e)
  | cons => rfl


namespace Service
variable {α : Type} (s : Service α) (a : α)

/-- The received bit is an actual appendant symbol. The contact which
caused its birth is also an earlier high on this very same orbit. -/
theorem generated {n : Nat} (e : s.visit n=a) :
    let d := s.stamp n
    let c := s.clock a
    let w := s.payload a
    ∃j<d.rank,written s.source w d.rank j (run (s.row a) d.receipt 164) ∧
      Reader.tick c s.source w j<d.date ∧
      Reader.pin c s.source w j<d.site ∧
      run (s.row a) (Reader.tick c s.source w j) (Reader.pin c s.source w j)=true := by
  subst a
  intro d c w
  obtain ⟨j,q,g⟩ := produced (s.ongoing (s.visit n)) (s.bounds n).2.2.1
  have z := s.current n
  have o := s.moving (s.visit n) q
  exact ⟨j,q,by rw [s.read _ (n:=n) rfl];exact g,
    Nat.lt_of_lt_of_eq o.1 z.1,by rw [←z.2];exact o.2,
    (s.commands _ j).trans g.1⟩

theorem ordered (n : Nat) :
    n<(s.stamp n).receipt ∧ (s.stamp n).receipt<(s.stamp (n+1)).receipt := by
  have k := s.bounds n
  have r := s.later n
  have l := (s.stamp n).before
  unfold Record.stop Record.landing at r
  unfold Record.receipt at *
  omega

/-- Select one retry number per stage, however sparse. Both a high
and a low at this appointment are literal readings of the same orbit. -/
theorem cofinal (H : Prop)
    (pos : (∃j,heads s.source (s.payload a) (s.rank j)=true) ↔ H)
    (permanent : H → ∃k,∀j,k≤j → heads s.source (s.payload a) (s.rank j)=true)
    (pick : Nat → Nat) (l : ∀n,pick n≤n) (t : Nat) :
    (∃n,s.visit n=a ∧ t≤(s.stamp n).receipt ∧
      Fast.marker (s.row a) ((s.stamp n).landing+(36181+68144*pick n))) ↔ H := by
  constructor
  · rintro ⟨n,u,_,z⟩
    exact (s.detect a H pos permanent 0).mp
      ⟨n,Nat.zero_le _,u,(s.retries a u _ (l n)).mp z⟩
  intro h
  obtain ⟨n,b,u,q⟩ := (s.detect a H pos permanent t).mpr h
  exact ⟨n,u,Nat.le_trans b (Nat.le_of_lt (s.ordered n).1),
    (s.retries a u _ (l n)).mpr q⟩

end Service

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
