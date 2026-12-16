import Rule30.QueueDialUnisonRanks

/-! Every permitted dilation and offset retains the same loss and
later real head. On a diagnostic copy that single head exchanges
the all-time verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

namespace Rate
variable (r : Rate) (n : Nat) (b : Bool) (u : Nat)
def tip := (r.cable n b u).tip
def report := (r.cable n b u).report
def swap (t : Nat) :=
  if t<r.launch n b then run (r.seed n b u) t else
    run (Copper.flip (run (r.seed n b u) (r.launch n b)) (r.tip n b u)) (t-r.launch n b)
def changed (i : Int) :=
  r.swap n b u (r.launch n b) (i+↑(r.stride*strobe b (late n)))

theorem trial : r.swap n b u=(r.cable n b u).trial b := by
  funext t
  rw [swap,r.assembled];rfl

theorem tailEast :
    let s := r.cable n b u
    ∀i>s.hi+s.tip-↑s.time,r.seed n b u i=false := by
  rw [r.assembled]
  dsimp only
  intro i l
  let s := r.cable n b u
  exact (Edge.restored (s.bounded b) s.time).2 0 (Nat.zero_le _) i
    (by simpa only [Int.natCast_zero,Int.add_zero] using l)

theorem tailWest :
    Lower (r.seed n b u) (0-41*↑(13-(4+(1+u))%13:Nat)) 0 := by
  let s := r.cable n b u
  have k : s.links-s.contact=1+u := by
    rw [Wire.links,show s.extra=u from rfl];omega
  rw [r.assembled]
  have h := s.source b
  rw [k] at h
  exact (Coupler.downstream h (13-(4+(1+u))%13)).phase (by omega)

theorem real :
    let c := r.clock n b u
    let j := late n
    Binary.parse c q.width (c.row (strobe b j)) j (b::tail n b)=true ∧
    c.row (strobe b j) (c.tap (j+1))=b ∧
    run (r.seed n b u) (r.launch n b) (r.tip n b u)=b := by
  have p := (r.advance n b u (late n)).2.1
  rw [Collision.bodyAt] at p
  have y : run (r.seed n b u) (r.launch n b) (r.tip n b u)=b := by
    rw [r.assembled,tip]
    let s := r.cable n b u
    simpa only [Int.natCast_zero,Nat.add_zero,Int.sub_zero] using s.path b 0 s.pos
  exact ⟨p,by rw [r.physical,r.head];exact y,y⟩

theorem excluded (j : Nat) (v : Word) :
    ¬Binary.parse (r.clock n b u) q.width (r.changed n b u) j (b::v)=true := by
  have a := Collision.ageAt b (late n)
  rw [Collision.bodyAt] at a
  apply Binary.noHead (c:=r.clock n b u) (n:=strobe b (late n)) a
  have k : (r.clock n b u).tap (late n+1)+↑(r.stride*strobe b (late n))=r.tip n b u :=
    r.head n b u
  have h : r.swap n b u (r.launch n b)=Copper.flip (run (r.seed n b u) (r.launch n b))
      (r.tip n b u) := by rw [swap,if_neg (by omega),Nat.sub_self,run]
  constructor
  · rw [changed,h,r.physical,k,Copper.flip,if_pos rfl,←launch];simp
  intro i l
  change (r.clock n b u).tap (late n+1)<i at l
  rw [changed,h,r.physical,Copper.flip,if_neg (by omega)];rfl

theorem cross :
    let s := r.cable n b u
    r.loss b+2<r.launch n b ∧
    ∃t,0<t ∧ t<s.span ∧ s.tip-↑t=r.spot n b u ∧
      run (r.seed n b u) (s.time+t) (r.spot n b u)=b ∧
      r.swap n b u (s.time+t) (r.spot n b u)= !b := by
  let s := r.cable n b u
  let t := r.gap n b-Collision.width n b+2
  have h := r.longer n b
  have p := r.order n b
  have l := Collision.lowerBound n b
  have g : s.time=r.launch n b := rfl
  have w : s.span=r.launch n b+1 := rfl
  have k : s.tip-↑t=r.spot n b u := by
    have e : r.origin n b u=s.tip-↑s.time := rfl
    rw [spot,highAt,oldSite,e];unfold t;omega
  have z : t<s.span := by unfold t;omega
  refine ⟨by omega,t,by unfold t;omega,z,k,?_,?_⟩
  · rw [r.assembled,←k];exact s.path _ _ z
  rw [r.trial,←k]
  change s.trial b (s.time+t) _=_
  rw [s.exchange _ _ (by omega)]
  exact s.path _ _ z

theorem correct :
    let has := ∃i,Copper.Flag.carries (now b i).tape
    let x := r.seed n b u
    (Watched.alarm.eventually x ↔ has) ∧ (Failed (run x) 0 ↔ has) ∧
    ((∃t,hit (r.swap n b u t) 0) ↔ ¬has) := by
  dsimp only
  rw [r.assembled,Collision.marked,r.trial]
  let s := r.cable n b u
  refine ⟨s.announce b,s.heartbeat b,?_⟩
  cases b
  · exact iff_of_true ⟨_,s.gained.1⟩ (by decide)
  exact iff_of_false (fun ⟨t,h⟩ => s.lost t h) (by decide)

end Rate
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
