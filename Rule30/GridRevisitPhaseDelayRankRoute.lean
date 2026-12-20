import Rule30.GridRevisitPhaseDelayRankInput
import Rule30.HiddenFollowPairAlarm

/-!
Every register handoff in this infinite continuation has a first
physical marker at its site. A diagnostic single-site edit steers
all later rounds. No diagnostic edit occurs in the original orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
open HiddenFollow HiddenFollow.Phase
open Pair (Bits Initial)
open Path (Report)
open Scan (Mark)
open HiddenTile.Relay (put)
open Ruler (frame)

def result (w : Bits) (k : Nat) := decide (weight w k%2=0)
def station (n : Nat) : Int := -175-3094*↑n
def whenAt (m n : Nat) := date m+9260*n

variable {f g : Bits} {k : Nat}

theorem report (h : Initial f g k) (w : Bits) (n : Nat) :
    Report (row f g w) (station n) (whenAt (length w k) n) (toggle (result w k) n) := by
  let m := length w k
  obtain ⟨a,b,c⟩ := stage (m+n)
  have q := Wander.station (pulse h w) (laid (west f g w) (m+n))
    (r:=whenAt m n) (i:=station n) (by rw [show Tally.mark State.low=500 by rfl,
      show Tap.value State.low=true by rfl,b];unfold whenAt date m;omega)
    (by rw [a];unfold station whenAt date;omega) (by unfold station;omega)
  have s : Wander.value true (work (m+n))=toggle (result w k) n := by
    rw [work,append,←List.append_assoc,←work,
      (Wander.algebra true (work m) (line n)).2.2.1,(stage m).2.2,
      show m=length w k by rfl,parity,(effects _ _).2.2]
    rfl
  rw [show Tap.value State.low=true by rfl,s] at q
  exact q

theorem first (h : Initial f g k) (w : Bits) :
    Report (row f g w) (-175) (date (length w k)) (result w k) := by
  simpa [station,whenAt,toggle] using report h w 0

theorem start (h : Initial f g k) (w : Bits) :
    Ready (run (row f g w) (date (length w k))) (-175) (result w k) := by
  intro n
  let m := length w k
  have t := laid (west f g w) (m+n)
  rw [work,append,←List.append_assoc,←work] at t
  have q := (Wander.enter t (pulse h w)).go (u:=work m)
  rw [←Ruler.add] at q
  have e := q.physical
  obtain ⟨a,b,c⟩ := stage m
  rw [show Tap.value State.low=true by rfl,show Tally.mark State.low=500 by rfl,a,b,c,
    show 744+3094*length w k+500+(1776+9260*m)=date m by unfold date m;omega,
    show (-132:Int)-1194-↑(2388+12354*m:Nat)+↑(date m)= -175-519 by unfold date;omega,
    show m=length w k by rfl,parity] at e
  exact e

theorem current (h : Initial f g k) (w : Bits) (n : Nat) :
    Ready (run (row f g w) (whenAt (length w k) n)) (station n) (toggle (result w k) n) := by
  rw [whenAt,run_add]
  exact (start h w).go n

theorem branch (h : Initial f g k) (w : Bits) (n : Nat) :
    let x := row f g w
    let t := whenAt (length w k) n
    let i := station n
    let d := toggle (result w k) n
    Report x i t d ∧ Report x (i-gap d) (t+hop d) (!d) ∧ run x (t+1776) (i-612)=d := by
  have z := (current h w n).steer
  refine ⟨report h w n,?_,?_⟩
  · let m := length w k
    let d := toggle (result w k) n
    let v := work (m+n)
    have y : Tally.Placed (row f g w) (-132) 22 (Wander.code (v++[.bare])++[.sample]) := by
      have b : work (m+n+1)=(v++[.bare])++[.bare,.op .invert,.op .hold] := by
        rw [work,append (m+n) 1] <;> simp [v,work,line,cycle,List.append_assoc]
      have e := laid (west f g w) (m+n+1)
      rw [b,(Wander.algebra true (v++[Wander.Cmd.bare]) [.bare,.op .invert,.op .hold]).2.2.2.2.1,List.append_assoc] at e
      apply Wander.take (v:=[.sample,.panel .invert,.sample,.panel .hold,.sample])
      rw [List.append_assoc]
      exact e
    have s : Wander.value true v=d := by
      unfold v d
      rw [work,append,←List.append_assoc,←work,
        (Wander.algebra true (work m) (line n)).2.2.1,(stage m).2.2,
        show m=length w k by rfl,parity,(effects _ _).2.2]
      rfl
    obtain ⟨a,_,c,b,_⟩ := Wander.algebra true v [.bare]
    obtain ⟨p,q,_⟩ := stage (m+n)
    have l : Wander.time true (v++[.bare])=1776+9260*(m+n)+hop d := by
      rw [b,s,show v=work (m+n) by rfl,q]
      rfl
    have u := Wander.station (pulse h w) y (r:=whenAt m n+hop d) (i:=station n-gap d) (by
      rw [show Tally.mark State.low=500 by rfl,show Tap.value State.low=true by rfl,l]
      unfold whenAt date m
      omega) (by
      rw [a,show v=work (m+n) by rfl,p,show Wander.space [.bare]=1194 by rfl]
      unfold station whenAt date
      cases d <;> simp only [gap,hop,Bool.false_eq_true,if_false,if_true] <;> omega)
      (by unfold station;cases d <;> simp [gap] <;> omega)
    rw [show Tap.value State.low=true by rfl,c,s] at u
    exact u
  rw [run_add]
  exact z.2

theorem never (h : ∀i,(f i && g i)=false) (w : Bits) (t : Nat) (d : Bool) :
    ¬Mark (run (row f g w) t) (-175) d := by
  have e := (laid (west f g w) t).wait (t:=t) (q:=22+t) (fun i _ => silent h w i) rfl
  intro y
  apply Wander.dark (i:= -175-↑t) e (by omega) (by rw [(Wander.sizes _).2.2,(stage _).1];omega) d
  intro i l
  rw [frame,show (-175:Int)-↑t+↑i+↑t= -175+↑i by omega]
  exact y i l

theorem signal (f g w : Bits) : Query.Signal (row f g w) ↔ ∃i,(f i && g i)=true := by
  constructor
  · rintro ⟨t,d,y⟩
    apply Classical.byContradiction
    intro e
    exact never (fun i => Bool.eq_false_iff.mpr (fun l => e ⟨i,l⟩)) w t d y
  rintro ⟨k,g⟩
  obtain ⟨i,h⟩ := Pair.least g
  exact ⟨date (length w i),result w i,((first h w).2.1 _).mpr rfl⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
