import Rule30.WatchHeadCanalSoloTripleTap

/-! Feed one selected live moving ray and its next value into the
stationary receiver. The response is insensitive to all further cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)
open Gate (entry port)
open TrackBeacon (Word)
open Retry.Selected (T J value)

def mount (p : Bool) (m : Nat) : Edge.Rack :=
  ⟨(lookup p m).width-21,(lookup p m).seed⟩

private theorem lengthBound : ∀p,∀m : Fin 256,
    allowed p m.val=true → 21≤(lookup p m.val).width := by decide +kernel

variable {p : Bool} {m : Nat}
variable (l : m<256) (h : allowed p m=true)

include l h in
theorem width : 21+(mount p m).d=(lookup p m).width := by
  have a : 21≤(lookup p m).width := lengthBound p ⟨m,l⟩ h
  simp only [mount];omega

include l h in
theorem linked (x : Row) (t n : Nat) :
    Prefix (run ((mount p m).board t n x) t) (Retry.start t n)
      (lookup p m).width (lookup p m).seed := by
  have e := width l h
  rw [Edge.Rack.restore]
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i hi
  rw [Edge.Rack.dock,if_neg (by omega),if_pos (by unfold Retry.start;omega),
    show (Retry.start t n+↑i-Retry.start t n).toNat=i by omega]
  rfl

include l h in
theorem mounted (x : Row) (t n : Nat) :
    Alarm ((mount p m).board t n x) ↔ m.testBit (code (run x t) (port t n))=true := by
  have a := linked l h x t n
  have e := width l h
  have g := response (allCases p m l h) a (Retry.space t n).2.1
  have same (i : Int) (k : 0≤i) :
      run ((mount p m).board t n x) t (Retry.start t n+↑(lookup p m).width+i)=run x t (port t n+i) := by
    rw [Edge.Rack.rays _ _ _ _ _ _ (by unfold Retry.start entry;omega)]
    congr 1;unfold Retry.start;omega
  have z := same 0 (by decide)
  simp only [Int.add_zero] at z
  rw [code,z,same 1 (by decide),same 2 (by decide)] at g
  refine Iff.trans ?_ g
  constructor
  · intro u
    apply Classical.byContradiction;intro v
    exact Armed.quiet ((mount p m).whole t n x
      (Armed.unbroken a.west (Retry.space t n).2.1 v)) u
  exact fun u => Retry.later u

theorem selected (P w : Word) (k n f : Nat) (e : allowed p (expand f)=true) :
    let c := Edge.Selected.device P w k n (mount p (expand f))
    let t := T P w k
    let i := c.tap (TrackSingleton.rank k)+↑t
    Alarm c.x ↔ f.testBit (pairIndex (run c.x t) i)=true := by
  dsimp only
  have a := linked (compact f) e (TrackSingleton.mount P w k n).x (T P w k) n
  have g := response (allCases p (expand f) (compact f) e) a (Retry.space (T P w k) n).2.1
  rw [view,←width (compact f) e] at g
  rw [(Edge.Selected.assigned P w k n (mount p (expand f))).1]
  simp only [Int.natCast_add] at g
  refine Iff.trans ?_ g
  constructor
  · intro u
    apply Classical.byContradiction;intro v
    exact Armed.quiet ((mount p (expand f)).whole _ _ _
      (Armed.unbroken a.west (Retry.space (T P w k) n).2.1 v)) u
  exact fun u => Retry.later u

def timed (c : Clock) (r t : Nat) :=
  2*(ray c r t).toNat+(ray c r (t+1)).toNat

theorem readPair (c : Clock) (r t : Nat) :
    pairIndex (run c.x t) (c.tap r+↑t)=timed c r t := by
  rw [pairIndex,timed,ray,ray,Ruler.frame,Ruler.frame,run]
  rw [show c.tap r+↑(t+1)=c.tap r+↑t+1 by omega]

theorem selectedPair (P w : Word) (k n f : Nat) (e : allowed p (expand f)=true) :
    let c := Edge.Selected.device P w k n (mount p (expand f))
    let r := TrackSingleton.rank k
    let t := T P w k
    (ray c r t=false ↔ TrackSingleton.contact (TrackSingleton.base P) k
      (TrackBeacon.queue P w k)=false) ∧
    (Alarm c.x ↔ f.testBit (timed c r t)=true) := by
  dsimp only
  have u := Edge.Selected.assigned P w k n (mount p (expand f))
  refine ⟨?_,?_⟩
  · rw [ray,Ruler.frame,u.1,u.2,Retry.Selected.physical]
  rw [←readPair]
  exact selected P w k n f e

theorem recurrent (c : Clock) (k L : Nat) (a b : Bool) :
    let r := TrackSingleton.rank k
    ∃t,L≤t ∧ t<L+2*(c.P*2^r) ∧ ray c r t=a ∧ ray c r (t+1)=b :=
  adjacent c (3*k+TrackSingleton.place k) L a b

theorem noDate (c : Clock) (k L f : Nat) (a b : Bool)
    (e : f.testBit (2*a.toNat+b.toNat)=true) :
    ∃t,L≤t ∧ f.testBit (timed c (TrackSingleton.rank k) t)=true := by
  obtain ⟨t,l,_,x,y⟩ := recurrent c k L a b
  exact ⟨t,l,by rw [timed,x,y,e]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
