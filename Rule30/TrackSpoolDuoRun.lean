import Rule30.TrackSpoolDuoProgram
import Rule30.DoubleRelayBobbinTrackTiming

/-! Initial word, complete first command, and complete second
command on one ordinary orbit. The physical dates use only the
fixed tables and the original number of framed symbols. The
tag-command costs below specify the comparison to the source
and are never used to schedule or select a physical observation. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 170000
set_option maxRecDepth 3000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def base (n i : Nat) := Quad.date (extent a c n+i)
def time (n i : Nat) := base a c n i + if i=1 then 1 else 0
def observe (y : Row) (z : Int) (n i : Nat) :=
  let s := base a c n i
  if i=0 then loaded a c y s z n else
  if i=1 then generated a c y s z n else reused a c y s z n
def shown (z : Int) (v : List (Sym α)) (i : Nat) :=
  observe a c (run (board a c z v) (time a c v.length i)) z v.length i

theorem ordered (n i : Nat) : time a c n i<time a c n (i+1) := by
  have d : base a c n i+1<base a c n (i+1) := by
    have := Nat.two_pow_pos (extent a c n+i)
    unfold base Quad.date Cross.time
    rw [←Nat.add_assoc,Nat.pow_succ]
    omega
  rw [time,time]
  split <;> split <;> omega

theorem active (z : Int) (v : List (Sym α)) (i : Nat) :
    ReadyAt a c (board a c z v) (base a c v.length i) z v :=
  ready _ _ _ _ (by omega)

theorem initial (z : Int) (v : List (Sym α)) : shown a c z v 0=a.raw c v := by
  simp only [shown,time,observe,show ¬(0:Nat)=1 by decide,↓reduceIte,Nat.add_zero]
  exact input (active a c z v 0)

def cost (P u : Word) := Timing.commands P u (Herald.depth u)

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {v : List (Sym α)} {t : Sym α} {w : List α}

include ne

theorem matchSource (g : Packed true w v) (e : Ready c w) :
    let P := a.program c
    let u := a.raw c v
    iterateSource CTS.next (Switch.source P u) (cost P u)=Switch.source P (Herald.written P u) := by
  obtain ⟨_,d,_⟩ := Track.trace c (a.extra c) ne e g
  have l := (project a c g e d).2.2
  have h : 0<(a.program c).length := by rw [Alphabet.program_length];exact a.size_pos c
  exact Timing.reached _ _ _ h l

theorem firstCommand (z : Int) (g : Packed true w (t::v)) (j : t≠.junk)
    (e : Ready c w) :
    shown a c z (t::v) 1=Herald.written (a.program c) (a.raw c (t::v)) := by
  simp only [shown,time,observe,show ¬(1:Nat)=0 by decide,↓reduceIte]
  exact (firstImage (active a c z (t::v) 1) g j).trans (written a c ne g e)

theorem secondCommand (z : Int) (g : Packed true w (t::v)) (j : t≠.junk)
    (e : Ready c w) (l : Track.kind c w≠.halt) (e' : Ready c (Track.step c w)) :
    shown a c z (t::v) 2=Herald.written (a.program c) (shown a c z (t::v) 1) := by
  have d := secondImage (active a c z (t::v) 2) g j e
  obtain ⟨f,u⟩ := fresh a c ne g e l
  obtain ⟨y,ys,r⟩ := leading a c ne g e j l
  dsimp only at d f u
  rw [r] at d f u
  rw [firstKind c f (by simp)] at d
  rw [firstCommand a c ne z g j e,←u]
  simp only [shown,time,observe,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,
    ↓reduceIte,Nat.add_zero]
  rw [d]
  exact written a c ne f e'

theorem commands (z : Int) (g : Packed true w (t::v)) (j : t≠.junk)
    (e : Ready c w) (l : Track.kind c w≠.halt) (e' : Ready c (Track.step c w)) :
    let P := a.program c
    let u := a.raw c (t::v)
    let f := shown a c z (t::v)
    let k := cost P u
    let d := cost P (f 1)
    f 0=u ∧
    iterateSource CTS.next (Switch.source P u) k=Switch.source P (f 1) ∧
    iterateSource CTS.next (Switch.source P u) (k+d)=Switch.source P (f 2) := by
  intro P u f k d
  have b : f 1=Herald.written P u := firstCommand _ _ ne z g j e
  have x : iterateSource CTS.next (Switch.source P u) k=Switch.source P (f 1) := by
    rw [b];exact matchSource _ _ ne g e
  refine ⟨initial a c z (t::v),x,?_⟩
  obtain ⟨r,p⟩ := fresh a c ne g e l
  have y : f 2=Herald.written P (f 1) := secondCommand _ _ ne z g j e l e'
  have u₀ : f 1=a.raw c (nextFrame a c (mode c w (t::v)) (t::v)) := b.trans p.symm
  rw [Code.plus,x,y]
  unfold d
  rw [u₀];exact matchSource _ _ ne r e'

end Rule30.TrackSpool.Duo
