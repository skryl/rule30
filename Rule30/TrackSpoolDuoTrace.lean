import Rule30.TrackSpoolDuo

/-! Physical scans will use the source alphabet as the unit of
framing, without changing any binary payload, junk, shadow,
guard or last symbol in the displayed command words. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {α : Type} (a : Alphabet α) (c : Controller α)
  {v t : List (Sym α)} {w : List α}

def expandAt (m : Mode) (q : Bool) (s : Sym α) :=
  Track.expand c (a.extra c) (lane m q) s
def pickAt (m : Mode) (q : Bool) (s : Sym α) : Word :=
  let l := lane m q
  Track.pick (l.stride a.B) (l.offset a.B) (a.block c (a.program c) s)
def writeAt (m : Mode) (q : Bool) (s : Sym α) :=
  (pickAt a c m q s).flatMap (Track.emit (a.program c))
def nextFrame (m : Mode) (v : List (Sym α)) :=
  walk c (expandAt a c m) false v
def image (m : Mode) (v : List (Sym α)) :=
  walk c (writeAt a c m) false v

theorem route (m : Mode) (q : Bool) (f : Aligned c m.kind v) {l : Lane}
    (d : Trace c (a.extra c) l v t) (z : lane m q=l) :
    walk c (expandAt a c m) q v=t ∧
    walk c (writeAt a c m) q v=(a.scan c l v).flatMap (Track.emit (a.program c)) := by
  induction d generalizing q with
  | last h =>
    simp only [walk,expandAt,writeAt,pickAt,z,List.append_nil]
    rw [Alphabet.scan,Alphabet.raw,Alphabet.tape,List.flatMap_singleton]
    exact ⟨trivial,rfl⟩
  | @cons l s v t h d ih =>
    subst l
    have y := move m q s f h
    obtain ⟨e,r⟩ := ih (q ^^ event c s)
      (fun b x u => f b x (List.mem_cons_of_mem _ u)) y
    rw [walk,walk,e,r,a.split_scan c v h,List.flatMap_append]
    exact ⟨rfl,rfl⟩

theorem project (g : Packed true w v) (e : Ready c w)
    (d : Trace c (a.extra c) (entry c w) v t) :
    nextFrame a c (mode c w v) v=t ∧
    image a c (mode c w v) v=Herald.written (a.program c) (a.raw c v) ∧
    (a.raw c v).length%2^(Herald.depth (a.raw c v)+2)=2^Herald.depth (a.raw c v) := by
  obtain ⟨k,u,r⟩ := entry_case a c w
  have z := a.end_offset c d
  rw [u,r] at z
  have b := finish_mod z
  have p : Herald.depth (a.raw c v)=k := Switch.Command.exactDepth b
  obtain ⟨s,h⟩ := route a c (mode c w v) false (uniform g e.2.1) d (start g e)
  refine ⟨s,?_,by rw [p];exact b⟩
  rw [Herald.written,Herald.strip,p]
  rw [Alphabet.scan,u,r] at h
  exact h

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
include ne

theorem written (g : Packed true w v) (e : Ready c w) :
    image a c (mode c w v) v=Herald.written (a.program c) (a.raw c v) := by
  obtain ⟨_,d,_⟩ := Track.trace c (a.extra c) ne e g
  exact (project a c g e d).2.1

theorem fresh (g : Packed true w v) (e : Ready c w) (l : kind c w≠.halt) :
    let u := nextFrame a c (mode c w v) v
    Packed true (Track.step c w) u ∧
    a.raw c u=Herald.written (a.program c) (a.raw c v) := by
  obtain ⟨t,d,h⟩ := Track.trace c (a.extra c) ne e g
  obtain ⟨k,z,_⟩ := project a c g e d
  dsimp only
  rw [k,←z]
  have p := (route a c (mode c w v) false (uniform g e.2.1) d (start g e)).2
  rw [a.scan_live c d ((entry_live c w).mpr l),a.restore] at p
  exact ⟨h l,p.symm⟩

theorem leading {s : Sym α} (g : Packed true w (s::v)) (e : Ready c w)
    (j : s≠.junk) (l : kind c w≠.halt) :
    ∃y t,nextFrame a c (mode c w (s::v)) (s::v)=.shadow y::t := by
  obtain ⟨_,d,_⟩ := Track.trace c (a.extra c) ne e g
  rw [(project a c g e d).1]
  exact Forecast.firstShadow c g j d ne l

end Rule30.TrackSpool.Duo
