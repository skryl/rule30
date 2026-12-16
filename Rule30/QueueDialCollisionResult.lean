import Rule30.QueueDialCollisionPass

/-! A later genuine head supplies the subsequent westbound flight,
the stationary alarm and the heartbeat failure. The chosen read
has a prepared appointment. The detector has no appointments. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
variable (n : Nat) (b : Bool) (u : Nat)

open Copper.Flag (mark carries)

def phase := 4+((wire n b u).links-(wire n b u).contact)
def west := (0:Int)-41*↑(13-phase n b u%13:Nat)
def east := (wire n b u).hi+(wire n b u).tip-↑(wire n b u).time

theorem tails :
    Lower (seed n b u) (west n b u) 0 ∧ ∀i>east n b u,seed n b u i=false := by
  let s := wire n b u
  have f := Coupler.downstream (s.source (payload n b)) (13-phase n b u%13)
  exact ⟨f.phase (by unfold phase;simp only [show s=wire n b u from rfl];omega),
    fun i l => (Edge.restored (s.bounded (payload n b)) s.time).2 0 (Nat.zero_le _) i (by simpa only [Int.natCast_zero,Int.add_zero] using l)⟩

theorem generated :
    let c := clock n b u
    let j := late n
    let s := wire n b u
    Binary.parse c q.width (c.row (strobe b j)) j (b::tail n b)=true ∧
    c.tap (j+1)+↑(read n b)=s.tip ∧
    run (seed n b u) (read n b) s.tip=b ∧
    ∀t<s.span,run (seed n b u) (read n b+t) (s.tip-↑t)=b := by
  have e := (advance n b u (late n)).2.1
  rw [bodyAt] at e
  let s := wire n b u
  have k : (clock n b u).tap (late n+1)+↑(read n b)=s.tip := by
    rw [head]
    change s.tip-↑s.time+↑s.time=s.tip
    omega
  have z (t : Nat) (l : t<s.span) :
      run (seed n b u) (read n b+t) (s.tip-↑t)=b := by
    rw [seed,emitted];exact s.path b _ l
  exact ⟨e,k,by simpa using z 0 s.pos,z⟩

def changed (i : Int) :=
  Copper.flip (run (seed n b u) (read n b)) (wire n b u).tip (i+↑(read n b))

theorem excluded (j : Nat) (v : Word) :
    ¬Binary.parse (clock n b u) q.width (changed n b u) j (b::v)=true := by
  have h := ageAt b (late n)
  rw [bodyAt] at h
  apply Binary.noHead (c:=clock n b u) (n:=strobe b (late n)) h
  have z := (generated n b u).2.1
  constructor
  · change changed n b u _≠run (seed n b u) (read n b) ((clock n b u).tap (late n+1)+↑(read n b))
    rw [changed,z,Copper.flip,if_pos rfl];simp
  intro i l
  change (clock n b u).tap (late n+1)<i at l
  change changed n b u i=run (seed n b u) (read n b) (i+↑(read n b))
  rw [changed,Copper.flip,if_neg (by omega)]

theorem exactAlarm :
    let x := seed n b u
    let has := ∃i,carries (now b i).tape
    (Watched.alarm.eventually x ↔ has) ∧ (Failed (run x) 0 ↔ has) := by
  dsimp only
  rw [seed,emitted,marked]
  exact ⟨(wire n b u).announce b,(wire n b u).heartbeat b⟩

theorem earlierMark :
    carries (now true 2).tape ∧ (∀i<2,¬carries (now true i).tape) ∧
    (now true 4).tape=mark ∧ (now true 5).tape=[true,true,false] :=
  ⟨⟨[false,false],[],rfl⟩,by
    intro i l;apply Copper.Flag.clean
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide,rfl,rfl⟩

theorem laterMark :
    let s := wire n true u
    (now true (late n-2)).tape=mark++flags (count n-1) ∧
    First (seed n true u) 0 s.report ∧ Broken (run (seed n true u)) 0 (s.report+1) ∧
    ∀t,¬hit (s.trial true t) 0 := by
  have a : late n-2=4*count n := by unfold late;omega
  rw [a,seed,emitted]
  exact ⟨again n,(wire n true u).active.1,(wire n true u).active.2,(wire n true u).lost⟩

theorem forever :
    let s := wire n false u
    (∀i,¬CTS.halted (now false i)) ∧
    (∀t,¬hit (run (seed n false u) t) 0) ∧ hit (s.trial false s.report) 0 ∧
    ∀t<s.report,¬hit (s.trial false t) 0 := by
  rw [seed,emitted]
  exact ⟨fun i => infinite false (i+1) _ (by omega),(wire n false u).quiet,(wire n false u).gained⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
