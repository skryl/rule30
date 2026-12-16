import Rule30.CouplerStampRead

/-! Every qualified physical release identifies the true input
among all attempts. The one-bit launch veto leaves that identifier
intact. Genuine selection and trial positions remain external. -/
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
open Current (stamp span hops Hear spanEq slope carried stopped enough date Range place openPin)
open Surge (rank scale)

open Weave.Counter (Program)
open Surge (selected index)
open Track.Twin.Fixed (P)

def Trial (w v : Word) (j n : Nat) :=
  let x := (code P).row w
  Signature x (wakeSite P w j n) (label P v) ∧
    Chorus.Admits x (wakeSite P w j n) (station P w j n)

theorem criteria (w v : Word) (j n : Nat) :
    Trial w v j n ↔ v=w ∧ Heard P w j n 0 := by
  unfold Trial
  dsimp only
  rw [identity,receives]

theorem intact (Q u : Word) (j n i : Nat) (l : ↑i≤east (label Q u)) :
    run (cut Q u j n) i (wakeSite Q u j n)=serial (label Q u) i := by
  have z := (edit Q u j n).after i
  have e : pin Q u j n-↑(span (label Q u) j)+↑i<wakeSite Q u j n := by
    unfold pin wakeSite Seal.tip
    omega
  rw [z.2 _ e,line,←run_add,←Seal.installed]
  exact read Q u (stamp Q u j n) i l

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem deliver (d : Halts (Two.step p) (Two.stopped p) z) :
    let w := Beacon.raw p z
    ∃i,selected w i ∧
      let j := index i
      (∀N,∃n,N≤n ∧ n<N+2^79 ∧ (∀v,Trial w v j n ↔ v=w) ∧ Report P w j n) ∧
      ∀n a,a≤span (label P w) j/4 → ¬Hear (run (cut P w j n) a) (station P w j n) := by
  obtain ⟨i,g,f⟩ := Surge.sender p z d
  have e : 67≤index i := by unfold index;omega
  refine ⟨i,g,?_,veto f.fires e⟩
  intro N
  obtain ⟨n,k,h,r⟩ := defer f.fires e N
  refine ⟨n,k,h,?_,r⟩
  intro v
  rw [criteria]
  exact ⟨And.left,fun a => ⟨a,r.2 _ (Nat.zero_le _)⟩⟩

theorem quiet (d : ¬Halts (Two.step p) (Two.stopped p) z) (i n : Nat)
    (g : selected (Beacon.raw p z) i) :
    let w := Beacon.raw p z
    ¬Chorus.Admits ((code P).row w) (wakeSite P w (index i) n) (station P w (index i) n) := by
  dsimp only
  rw [receives]
  exact silence (Surge.silent p z d i g).1 (by unfold index;omega) n _ (Nat.zero_le _)

theorem fixed (v : Word) (N : Nat) :
    let w := Beacon.raw p z
    (∃i n,N≤n ∧ selected w i ∧ Trial w v (index i) n) ↔
      Halts (Two.step p) (Two.stopped p) z ∧ v=w := by
  constructor
  · rintro ⟨i,n,_,g,a⟩
    exact ⟨Classical.byContradiction (fun d => quiet p z d i n g a.2),
      ((criteria ..).mp a).1⟩
  rintro ⟨d,rfl⟩
  obtain ⟨i,g,r,_⟩ := deliver p z d
  obtain ⟨n,h,_,q,_⟩ := r N
  exact ⟨i,n,h,g,(q _).mpr rfl⟩

end Rule30.Coupler.Stamp
