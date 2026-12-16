import Rule30.DoubleRelayBobbinTrackSoloFenceCausal

/-! Fix the last pilot sample high by changing the tap voltage, preserving the tap location and recomputing its reader phase. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair

def alarm (x : Row) (t : Nat) := run x t 11=false ∧ run x (t+1) 11=false

/-- Left permutivity makes the first changed ray independent of
its own initial bit. Earlier moving equality here is strict. -/
theorem aperture {c z : Clock} {j : Nat}
    (e : c.P=z.P) (h : ∀i>c.tap j,c.x i=z.x i) : c.tap j=z.tap j := by
  let d := c.tap j
  have f (i : Int) (l : d<i) : c.row (2^j) i=z.row (2^j) i := by
    rw [Clock.row,Clock.row,e]
    exact Ruler.same (a:=i) (fun i b => h _ (Int.lt_of_lt_of_le l b)) _ _ (Int.le_refl _)
  have m : z.row (2^j) d≠z.x d := by
    have a : c.row (2^j) d≠c.x d := (c.change j).1
    by_cases b : c.x d=z.x d
    · have eq : c.row (2^j) d=z.row (2^j) d := by
        rw [Clock.row,Clock.row,e]
        exact Ruler.same (a:=d) (fun i l => by
          by_cases r : i=d
          · rw [r];exact b
          exact h i (by omega)) _ _ (Int.le_refl _)
      rwa [←eq,←b]
    have k : c.row (2^j) d≠z.row (2^j) d := by
      rw [Clock.row,Clock.row,e]
      exact (Ruler.front (x:=c.x) (y:=z.x) (j:=d) ⟨b,h⟩ _).1
    exact (show ∀p q r s : Bool,p≠q → r≠s → p≠r → q≠s by decide) _ _ _ _ k b a
  rcases Int.lt_trichotomy d (z.tap j) with l|l|l
  · exact False.elim ((z.change j).1 ((f _ l).symm.trans (((c.change j).2 _ l).trans (h _ l))))
  · exact l
  exact False.elim (m ((z.change j).2 d l))

variable {s : Job} (p : Stage s)

/-- Restart at the cut itself. The location stays fixed, while
the moving reader handles any change in the voltage phase. -/
def tune : Stage s := ⟨p.pilot,p.depth,p.upper⟩

theorem tap : (tune p).clock.tap (3*p.rank+1)=p.ray :=
  (aperture (c:=p.clock) (z:=(tune p).clock) (j:=3*p.rank+1) rfl
    (fun _ l => (tune p).keeps _ (by
      change (11:Int)-↑p.depth<_
      rw [p.margin.2]
      exact l))).symm

theorem cut : run (tune p).pilot p.depth 11=true :=
  (tune p).plays 0

def fire := Reader.tick (tune p).clock s.source s.payload p.rank
def steps := fire p-p.depth
def arrival := fire p+steps p

theorem spacious : 100<steps p ∧ p.depth+steps p=fire p := by
  let c := (tune p).clock
  have a : _≤fire p := (Reader.interval c s.live p.rank).1
  have b := Resume.size c p.rank
  have g := Resume.gap_le c p.rank
  have d : (11:Int)-↑p.depth=c.tap (3*p.rank+1) := p.margin.2.trans (tap p).symm
  unfold Clock.tap at d
  rw [show c.d=38 from rfl] at d
  unfold Resume.gap at g
  unfold steps
  omega

theorem room : 1<steps p ∧ p.depth+steps p=fire p := by
  have := spacious p
  omega

theorem release : arrival p=p.depth+2*steps p := by
  have e := room p
  unfold arrival
  omega

theorem pin : Reader.pin (tune p).clock s.source s.payload p.rank=11+↑(steps p) := by
  change (tune p).clock.tap (3*p.rank+1)+↑(fire p)=_
  rw [tap]
  have a := p.margin.2
  have b := room p
  omega

theorem head :
    run (tune p).pilot (fire p) (11+↑(steps p))=heads s.source s.payload p.rank := by
  rw [←pin]
  exact Reader.read (tune p).clock s.live p.rank

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
