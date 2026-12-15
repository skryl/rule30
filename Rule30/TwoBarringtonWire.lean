import Rule30.TwoBarringtonAlarm
import Rule30.TwoFeedbackFiveWire

/-!
At each command launch a literal appears on the raw wire. Only the
leading request is claimed to be a one-cell choice on the *initial*
row. The inverse loader may mix later bits in the initial tape.
-/
namespace Rule30.Two.Barrington
open Feedback Feedback.Five
open Pulse.Five (Formula)
variable {α : Type}

def query (f : Formula α) : Int := 6*↑(span f)-1
def source (f : Formula α) : List (Pin α) := compile f .a false

theorem switch (f : Formula α) (v : α → Bool) (i : Int) :
    install f v true i≠install f v false i ↔ i=query f := by
  rw [install,install,commands,commands,Five.single,List.length_map]
  rfl

def wire (f : Formula α) (k : Nat) := query f-18*k

theorem launch (f : Formula α) (v : α → Bool) (wanted : Bool)
    (u w : List Bool) (b : Bool) (eq : commands f v wanted=u++b::w) :
    run (install f v wanted) (39*u.length) (wire f u.length)=b := by
  let d := delay (count f)
  have a := start (commands f v wanted) d 2
  rw [eq] at a
  have h := a.execute.command
  have e : (u++b::w).length=count f := by rw [← eq,count_eq]
  change run (Five.seed (u++b::w) d 2) (13*(3*u.length)) (-1-6*↑(3*u.length:Nat))=b at h
  unfold install board placed Wall.place
  rw [eq,e,Recurrent.translate]
  rw [show 39*u.length=13*(3*u.length) by omega,
      show wire f u.length-6*↑(turns (count f)+delay (count f))= -1-6*↑(3*u.length:Nat)
        by unfold wire query span;omega]
  exact h

theorem leading (f : Formula α) (v : α → Bool) (wanted : Bool) :
    install f v wanted (query f)=wanted := by
  simpa [wire,Rule30.run] using launch f v wanted [] ((source f).map (read v)) wanted rfl

theorem physical (f : Formula α) (v : α → Bool) (wanted : Bool)
    (u w : List (Pin α)) (p : Pin α) (eq : source f=u++p::w) :
    let i := u.length+1
    run (install f v wanted) (39*i) (wire f i)=read v p := by
  have e : commands f v wanted=(wanted::u.map (read v))++read v p::w.map (read v) := by
    rw [commands,show compile f .a false=u++p::w from eq,List.map_append,List.map_cons,
      List.cons_append]
  simpa only [List.length_cons,List.length_map] using launch f v wanted _ _ _ e

end Rule30.Two.Barrington
