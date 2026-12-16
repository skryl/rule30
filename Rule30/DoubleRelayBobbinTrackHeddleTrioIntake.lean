import Rule30.DoubleRelayBobbinTrackHeddleFeedMemory
import Rule30.DoubleRelayBobbinTrackHeddleTrioRepeat

/-! A selected moving tag command controls every subsequent generated pair on a second, fixed cyclic program, in the same unedited Rule 30 orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Intake
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Feed.Memory (plug)
open Post

/-- An exact suffix reader, including absence of reports between ticks. -/
structure Carries (x : Row) (b : Bool) : Prop where
  reports : ∀t q,decode (run x t)=some q ↔ ∃k,t=tick k ∧ q=state b k
  raw : ∀k,bitAt x k=head b k
  writes : ∀n,[bitAt x (3*n+2),bitAt x (3*n+3),bitAt x (3*n+4)]=
    written b (3*n) ++ written b (3*n+1) ++ written b (3*n+2)
  later : ∀n,run x (11*n) 2=b ∧ run x (11*n+6) 3=(!b)
  alarm : ∀t,Hold.hit (sample x) t ↔ b=true ∧ t%11=0

theorem carries (s : Safe x b) : Carries x b := by
  refine ⟨every s,receive s,?_,?_,s.alarm⟩
  · intro n
    obtain ⟨v,e,_⟩ := again s n
    rw [List.cons.injEq,List.cons.injEq] at v
    rw [v.1,v.2.1] at e
    exact e
  intro n
  rw [run_add]
  have p := pins (s.cycle n)
  exact ⟨p.1,p.2.2.2.2.2.1⟩

variable {p : Program} {w : Word} (i : Nat) (h : Reader.Live p w)
include h in
theorem selected :
    Safe (run (Feed.row p w i plug) (Feed.date p w i+77)) (heads p w i) := by
  rw [run_add]
  have y := Switch.stores (Feed.ready p w i plug) (fun k l => (Feed.loaded p w i plug k l).symm)
  have d : Feed.start p w i plug 34=heads p w i := Feed.delivered i plug h
  rw [←d]
  exact y

include h in
theorem generated (l : w.length≤i) :
    let x := Feed.row p w i plug
    let t := Feed.date p w i
    ∃j<i,Dovetail.written p w i j (run x t 34) ∧
      Feed.time p w i plug j<t ∧ Feed.pin p w i plug j<34 ∧
      run x (Feed.time p w i plug j) (Feed.pin p w i plug j)=true ∧
      Carries (run x (t+77)) (run x t 34) := by
  intro x t
  obtain ⟨j,a,b,c,d,e⟩ := Feed.generated i plug h l
  refine ⟨j,a,b,c,d,e,?_⟩
  rw [show run x t 34=heads p w i from Feed.delivered i plug h]
  exact carries (selected i h)

open Reader.Jobs (Job service payload)
theorem job (a : Job) (k : Nat) :
    Carries (run (Feed.Memory.machine a k)
      (Feed.date service.source (payload a) (Feed.Pulse.index a k)+77)) (Feed.Pulse.decision a k) := by
  rw [Feed.Pulse.value]
  exact carries (selected _ (service.ongoing a))

end Intake

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
