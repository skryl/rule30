import Rule30.CouplerSeal

/-! Recover the header and its length from the initial row.
Two exposed highs border the literal bits before the one-tick
change of frame. The exposed western high survives that tick. -/
namespace Rule30.Coupler.Seal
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

def leader := (raw (prog [])).take 52
def tail : Word := [false,false,false,false]

theorem header (P : Word) :
    raw (prog P)=leader ++ (P.flatMap Track.Shape.bit ++ tail) := by
  change (Track.Shape.appendants P).flatten=_
  rw [Track.Shape.fixed]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

private theorem decode {P Q : Word}
    (h : P.flatMap Track.Shape.bit=Q.flatMap Track.Shape.bit) : P=Q := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all [Track.Shape.bit]
  | cons a P ih =>
    cases Q with
    | nil => simp [Track.Shape.bit] at h
    | cons b Q =>
      simp only [List.flatMap_cons,Track.Shape.bit,List.cons_append,List.nil_append,
        List.cons.injEq] at h
      obtain ⟨_,_,_,e,_,_,_,_,h⟩ := h
      rw [e,ih h]

private theorem lit (v : Word) : (rawOrigin (false::false::v)).x 0=true := by
  let w := false::false::v
  let x := HeadSplit.header w.length (Watched.pack w)
  change localRule (x 0) (x 1) (x 2)=true
  have l : 2≤w.length := by simp [w]
  have r : x 1=false := by
    rw [show x=HeadSplit.header w.length (Watched.pack w) from rfl,
      HeadSplit.header,if_neg (by omega),if_pos (by omega),Watched.pack_bit]
    rfl
  have s : x 2=false := by
    rw [show x=HeadSplit.header w.length (Watched.pack w) from rfl,
      HeadSplit.header,if_neg (by omega),if_pos (by omega),Watched.pack_bit]
    rfl
  rw [r,s]
  rfl

theorem start (P : Word) : Initial (yard P) (-1) := by
  refine ⟨Current.openPin P,?_⟩
  rw [Current.header _ _ (by decide),Current.ref,header]
  exact lit (List.drop 2 leader ++ (P.flatMap Track.Shape.bit ++ tail))

theorem beyond (P : Word) (i : Int) (h : east P<i) : yard P i=false := by
  unfold east at h
  rw [Current.header _ _ (by omega)]
  exact (room _).2 i (by omega)

theorem distinguish {P Q : Word} (h : yard P=yard Q) : P=Q := by
  have e : east P=east Q := by
    rcases Int.lt_trichotomy (east P) (east Q) with l|l|l
    · have y := beyond P _ l
      rw [h,led] at y
      contradiction
    · exact l
    have y := beyond Q _ l
    rw [←h,led] at y
    contradiction
  unfold east at e
  have l : (raw (prog P)).length=(raw (prog Q)).length := by omega
  have g : (clock P).P=(clock Q).P := by
    change (rawOrigin (raw (prog P))).P=(rawOrigin (raw (prog Q))).P
    rw [power,power,orderOf,orderOf,l]
  have f : raw (prog P)=raw (prog Q) := by
    apply Eq.trans (Current.loaded P).symm
    apply Eq.trans _ (Current.loaded Q)
    unfold Clock.table
    rw [l,g,show (clock P).x=(clock Q).x from h]
    rfl
  rw [header,header] at f
  exact decode (List.append_cancel_right (List.append_cancel_left f))

end Rule30.Coupler.Seal
