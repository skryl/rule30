import Rule30.LampStopShuttleFanPath
import Rule30.LampStopSailDriver

/-!
One orbit with five successive single-row displays. The first three
use fresh marks at ages 0, 1 and 54. The next two use Sail's
returned packet field and generated register. Replacing any valid
subset of the age-54 records changes the entire subsequent orbit,
including both later displays and the infinite alarm train.
-/
namespace Rule30.LampStop.Shuttle.Relay
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

def calendar (l e : Nat) := if e≤2 then Fan.age e else Sail.calendar l e
def project (x : Row) (l n e : Nat) :=
  if e≤2 then Fan.projection x (Sail.width l n) l e else Sail.decode x l n e

theorem calendarLater (l e : Nat) (h : 2<e) : calendar l e=Sail.calendar l e :=
  if_neg (by omega)

theorem increasing (l e : Nat) (h : e<4) : calendar l e<calendar l (e+1) := by
  rcases show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega with rfl|rfl|rfl|rfl
  · exact show 0<1 by decide
  · exact show 1<54 by decide
  · have g := (Sail.window l 0).1
    exact show 54<Sail.atTime l 0 by omega
  exact Sail.ordered l 0

theorem family (l n : Nat) : Record.Family (Sail.loader n) l (Sail.width l n) := by
  refine ⟨fun bs h => ?_,stateBit true,Sail.idle (Sail.delay l n),fun bs h => ?_⟩
  · simp [Sail.loader,Sail.full,h]
  have commute (s : Nat) : Sail.idle s++[0]=[0]++Sail.idle s := by
    rw [Sail.idle,show ([0]:Commands)=List.replicate 1 0 from rfl,
      List.replicate_append_replicate,List.replicate_append_replicate,Nat.add_comm]
  simp only [Sail.loader,Sail.commands,Sail.sectionAt,commands,List.append_assoc,h,commute]

theorem shown {n : Nat} (a : 1≤n) (bs : Word) (e : Nat) (l : e≤4) :
    project (run ((Sail.code n).row bs) (calendar bs.length e)) bs.length n e=
      iterateSource CTS.next (source bs) (Code.elapsed (source bs) e) := by
  rw [calendar,project]
  by_cases v : e≤2
  · rw [if_pos v,if_pos v,Code.source]
    exact Fan.early _ (Sail.mounted _ _) _ v
  rw [if_neg v,if_neg v]
  exact Sail.shown a _ _ l

theorem recover (n : Nat) (bs : Word) (j : Nat) (l : j<bs.length)
    (i : Int) (h : Record.band (Sail.width bs.length n) j i) :
    let m := Sail.width bs.length n
    let y := run ((Sail.code n).row bs) 54
    y i=Record.atTime 54 (y (Fan.pin m (2*j+3) 2)) (i-Record.focus m j) := by
  have a := List.getElem?_eq_getElem l
  have d := Sail.mounted n bs _ _ (Record.ticketAt a)
  rw [Nat.zero_add] at d
  have r : run ((Sail.code n).row bs) 54 (Fan.pin (Sail.width bs.length n) (2*j+3) 2)=bs[j] :=
    (Fan.observe d (Nat.le_refl 2)).2.2
  dsimp only
  rw [r]
  exact (family _ n).coded rfl a (by decide) h

def changed (n : Nat) (bs cs : Word) (t : Nat) :=
  let x := (Sail.code n).row bs
  if t<54 then run x t else
    run (Record.set (Sail.width bs.length n) 54 0 cs (run x 54)) (t-54)

theorem after (n : Nat) (bs cs : Word) (q : bs.length=cs.length) (t : Nat) (l : 54≤t) :
    changed n bs cs t=run ((Sail.code n).row cs) t := by
  have g := (family bs.length n).replace bs cs rfl q.symm (t:=54) (by decide)
  rw [changed,if_neg (by omega),Sail.code,g,←run_add,Nat.add_sub_of_le l]

theorem displayed {n : Nat} (a : 1≤n) (bs cs : Word) (q : bs.length=cs.length)
    (e : Nat) (l : e≤4) :
    let c := source (if e<2 then bs else cs)
    project (changed n bs cs (calendar bs.length e)) bs.length n e=
      iterateSource CTS.next c (Code.elapsed c e) := by
  dsimp only
  by_cases lt : e<2
  · have g : calendar bs.length e<54 := by
      rcases show e=0 ∨ e=1 by omega with rfl|rfl <;> simp [calendar,Fan.age]
    rw [if_pos lt,changed,if_pos g]
    exact shown a _ _ l
  have g : 54≤calendar bs.length e := by
    have b : calendar bs.length 2<calendar bs.length 3 := increasing bs.length 2 (by decide)
    have d : calendar bs.length 3<calendar bs.length 4 := increasing bs.length 3 (by decide)
    have h : calendar bs.length 2=54 := rfl
    rcases show e=2 ∨ e=3 ∨ e=4 by omega with rfl|rfl|rfl <;> omega
  rw [if_neg lt,after _ _ _ q _ g,q]
  exact shown a _ _ l

theorem train (n : Nat) (bs cs : Word) (q : bs.length=cs.length) (t : Nat) :
    pulse.fires (changed n bs cs t) ↔ Sail.date bs.length n≤t ∧
      (t-Sail.date bs.length n)%17=0 ∧ Halts CTS.next CTS.halted (source cs) := by
  by_cases lt : t<54
  · rw [changed,if_pos lt,Sail.train]
    simp [show ¬Sail.date bs.length n≤t by unfold Sail.date Sail.width;omega]
  rw [after _ _ _ q _ (by omega),Sail.train,q]

end Rule30.LampStop.Shuttle.Relay
