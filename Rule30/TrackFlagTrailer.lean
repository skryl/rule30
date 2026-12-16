import Rule30.TrackFlagScanner
import Rule30.TrackFlagLength

/-! One finite alternating trailer on the original literal tape.
A streaming scan accepts exactly once, on the trial corresponding
to the installed word length. No epoch alignment is required. -/
namespace Rule30.TrackFlag.Scanner
open Stripe (phase parity)
open DoubleRelay.Bobbin
open TrackBeacon (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

def span (j : Nat) := 10*start j+4
def suffix (j : Nat) : Word := List.ofFn fun i : Fin (span j) => parity i
def pad (j : Nat) : Word := false::true::suffix j
def loaded (q : Nat) (b : Bool) (u : Word) :=
  scheduled q b (Weave.input u) (pad u.length)

variable (q : Nat) (b : Bool) (u : Word)

theorem east (r : Nat) :
    (loaded q b u).x (13243+↑((Weave.input u).length+r:Nat))=
      ((pad u.length++[true])[r]?).getD false := by
  rw [show (loaded q b u).x=arranged q b (Weave.input u) (pad u.length) from rfl,
    readAt,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem boundary :
    (loaded q b u).x (mark u.length-1)=true := by
  have e := east q b u 1
  rw [Weave.length,show (13243:Int)+↑(8*u.length+1:Nat)=mark u.length-1 by unfold mark;omega] at e
  exact e

theorem cells (r : Nat) :
    (loaded q b u).x (mark u.length+↑r)=
      ((suffix u.length++[true])[r]?).getD false := by
  have e := east q b u (r+2)
  rw [Weave.length,show (13243:Int)+↑(8*u.length+(r+2):Nat)=mark u.length+↑r by unfold mark;omega] at e
  rw [pad,List.cons_append,List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_succ] at e
  exact e

theorem stripe (r : Nat) (h : r<span u.length) :
    (loaded q b u).x (mark u.length+↑r)=parity r := by
  have l : r<(suffix u.length).length := by rw [suffix,List.length_ofFn];exact h
  rw [cells,List.getElem?_append_left l,List.getElem?_eq_getElem l]
  simp only [suffix,List.getElem_ofFn]
  rfl

theorem between (r : Nat) (h : r%2=1) :
    (loaded q b u).x (mark u.length+↑r)=false := by
  by_cases a : r<span u.length
  · rw [stripe _ _ _ _ a,parity,decide_eq_false (by omega)]
  rw [cells,List.getElem?_eq_none (by
    simp only [List.length_append,suffix,List.length_ofFn,List.length_cons,List.length_nil]
    unfold span at *
    omega)]
  rfl

private theorem gap (u : Word) (j : Nat) (l : j<u.length) :
    (Weave.input u)[8*j+2]?=some false := by
  induction u generalizing j with
  | nil => simp at l
  | cons x u ih =>
    rw [Weave.input,List.flatMap_cons]
    rw [List.length_cons] at l
    cases j with
    | zero => cases x <;> rfl
    | succ j =>
      have e : (Weave.letter x).length=8 := by cases x <;> rfl
      rw [List.getElem?_append_right (by omega),e,show 8*(j+1)+2-8=8*j+2 by omega]
      exact ih _ (by omega)

theorem before (j : Nat) (l : j<u.length) :
    (loaded q b u).x (mark j)=false := by
  rw [show (loaded q b u).x=arranged q b (Weave.input u) (pad u.length) from rfl,
    show mark j=13243+↑(8*j+2:Nat) by unfold mark;omega,readAt,List.append_assoc,
    List.getElem?_append_left (by rw [Weave.length];omega),gap u j l]
  rfl

theorem after (j : Nat) (l : u.length<j) :
    (loaded q b u).x (mark j-1)=false := by
  rw [show mark j-1=mark u.length+↑(8*(j-u.length)-1:Nat) by unfold mark;omega]
  exact between q b u _ (by omega)

theorem lights :
    fire (loaded q b u).x (last u.length)=true := by
  apply (checked _ _).mpr
  apply Stripe.window _ (even _)
  rw [phase,Ruler.origin]
  exact ⟨fun j a => by rw [Nat.zero_add];exact stripe q b u j (by unfold span;omega),
    boundary q b u⟩

theorem once (t : Nat) :
    fire (loaded q b u).x t=true ↔ t=last u.length := by
  constructor
  · intro f
    obtain ⟨a,d⟩ := witness f
    rcases Nat.lt_trichotomy (label t) u.length with h|h|h
    · rw [before _ _ _ _ h] at d
      contradiction
    · exact (due f).trans (congrArg last h)
    rw [after _ _ _ _ h] at a
    contradiction
  rintro rfl
  exact lights q b u

end Rule30.TrackFlag.Scanner
