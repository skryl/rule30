import Rule30.DoubleRelayBobbinTrackSoloFenceCallProbe

/-! Arm without reading a date. The station gets one high followed by
three lows. Its next high is also the first sample of the following pilot. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {s : Job} (p : Stage s)

def base := p.receipt-10
def date := base p+5

theorem room : 6<p.hops ∧ p.depth+4≤base p ∧
    base p+10=p.depth+2*p.hops ∧ date p=p.tick+(p.hops-5) := by
  have a := p.room
  have b := Pulse.duration p
  have c := p.margin
  have d := p.release
  unfold date base
  omega

def adjusted := put (probe p.depth p.tick) (base p) false p.next.x

def mark := fill (view 0) (base p+1) (fun d => decide (d=base p+1)) (adjusted p) 4

def Fits (x : Row) :=
  Keep p.next.x x (base p) ∧ probe p.depth p.tick x (base p)=false ∧
    ∀ d, base p<d → d<date p → run x d 11=decide (d=base p+1)

theorem fits : Fits p (mark p) := by
  have q := filled (direct 0) (base p+1) (fun d => decide (d=base p+1)) (adjusted p) 4
  have w : Keep p.next.x (adjusted p) (base p) := prior _ _ _ _
  refine ⟨w.join (q.1.small (by omega)),?_,?_⟩
  · exact ((port _ _).same q.1).symm.trans (written (port _ _) _ _ _)
  · intro d l h
    rw [←view_eq]
    exact q.2 d l (by unfold date at h;omega)

def advance : Stage s where
  x := mark p
  beginAt := date p
  header i l := ((fits p).1 i (by omega)).symm.trans (p.next.header i l)

theorem keeps : Keep p.x (advance p).x p.beginAt := by
  have a := p.margin
  have := room p
  exact p.hold.join ((fits p).1.small (by omega))

theorem progress : 2^(3*(p.beginAt+100)) + 837*p.beginAt + 75000 ≤ date p := by
  have := Pulse.span p
  unfold date base
  omega

variable {p} {x y : Row}

theorem Fits.move (h : Fits p x) (k : Keep x y (date p)) : Fits p y := by
  unfold date at k
  refine ⟨h.1.join (k.small (by omega)),?_,?_⟩
  · exact ((port _ _).same (k.small (by omega))).symm.trans h.2.1
  · intro d l r
    exact (k.sample r).symm.trans (h.2.2 d l r)

theorem Fits.start (h : Fits p x) : run x p.beginAt 11=true := by
  have := room p
  have := p.margin
  exact (h.1.sample (by omega)).symm.trans p.ready.start

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
