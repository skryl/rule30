import Rule30.CompassBellApertureSevenSoundPortRivetOctaveView

/-! After submission a low observed at the expected high
makes the displayed tape empty. Otherwise the local period
thirteen supplies eight literal commands per round forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def picks (f : Nat → Bool) : Nat → Word
  | 0 => if f 0 then [f 2,f 3,f 5,f 8,f 9,f 11,f 12,f 0] else []
  | 1 => [f 0,f 5,f 6,f 14,f 15,f 17,f 1]
  | 2 => [f 1,f 2,f 3,f 7,f 8,f 0]
  | 3 => [f 2,f 4,f 5,f 8,f 0]
  | 4 => [f 0,f 2,f 6,f 1]
  | 5 => [f 2,f 3,f 0]
  | 6 => [f 0,f 1]
  | _ => [f 0]

def laterView (x : Row) (r : Nat) := picks (fun i=>x (0-↑i)) r
def read (x : Row) (m k : Nat) : Word :=
  if k<stop m then earlyView x m k
  else if k=stop m then [x (target m-1)]
  else if k=stop m+1 then [x (target m)]
  else laterView x ((k-endSlot m)%8)
def view (y : Nat → Row) (m k : Nat) := read (y (time m k)) m k
def Covers (w : Word) (k : Nat) := k≤endSlot w.length ∨ Rail.odd w=false
def Aligned (x : Row) (w : Word) :=
  ∀k,Covers w k → view (run x) w.length k=(current w (index w k)).tape

variable {w : Word} {x : Row} {k r : Nat}

theorem readLoop (a : Lower x 0 (12+r)) (g : r<8) : laterView x r=loop.drop r := by
  have e : (fun i : Nat=>x (0-↑i))=ground (12+r) := funext a
  have c : ∀j : Fin 8,picks (ground (12+j.val)) j.val=loop.drop j.val := by decide +kernel
  rw [laterView,e];exact c ⟨r,g⟩

theorem lastView (y : Nat → Row) (m j : Nat) :
    view y m (endSlot m+j)=laterView (y (laterAt m j)) (j%8) := by
  rw [view,atLoop,read,if_neg (by unfold endSlot;omega),if_neg (by unfold endSlot;omega),
    if_neg (by unfold endSlot;omega),Nat.add_sub_cancel_left]

theorem quiet (h : Rail.odd w=false) (i : Nat) :
    Lower (run (board w) i) 0 (8+i) := by
  obtain ⟨a,b⟩ := held (initial w)
  rw [h] at b
  have v := (a.off b).1
  have e := a.fresh.toReady.intact (j:=i) (fun j _=>v j)
  exact (e.1 i (by omega)).1

theorem continuing (h : Rail.odd w=false) (j : Nat) :
    view (run (board w)) w.length (endSlot w.length+j)=
      (current w (index w (endSlot w.length+j))).tape := by
  rw [lastView,endIndex]
  have e := cycle h (j/8) (r:=j%8) (by omega)
  rw [show turn w (j/8)+j%8=finish w+j by unfold turn;omega] at e
  rw [e]
  exact readLoop ((quiet h _).phase (by unfold laterAt first Pin.first;omega)) (by omega)

theorem empty (h : Rail.odd w=true) :
    view (run (board w)) w.length (endSlot w.length)=[] := by
  have e := activation (initial w)
  rw [h] at e
  change Pin.Ring (run (board w)) (submit w.length) 0 at e
  rw [view,(finalAt _).2.2,read,if_neg (by unfold endSlot;omega),if_neg (by unfold endSlot;omega),
    if_neg (by unfold endSlot;omega),Nat.sub_self,show 0%8=0 by decide,laterView,picks,
    first,Int.natCast_zero,Int.sub_zero,e.missed]
  rfl

theorem lateView (w : Word) (a : stop w.length≤k) (g : Covers w k) :
    view (run (board w)) w.length k=(current w (index w k)).tape := by
  by_cases l : k<endSlot w.length
  · have e := couple (initial w)
    rcases show k=stop w.length ∨ k=stop w.length+1 by unfold endSlot at l;omega with u|u
    · have z := later w 0
      rw [Nat.add_zero,Nat.add_zero] at z
      rw [u,z,view,(finalAt _).1,read,if_neg (by omega),if_pos rfl]
      exact e.1.symm
    rw [u,later,view,(finalAt _).2.1,read,if_neg (by omega),if_neg (by omega),if_pos rfl]
    exact e.2.1.symm
  cases h : Rail.odd w
  · obtain ⟨j,rfl⟩ : ∃j : Nat,k=endSlot w.length+j := ⟨k-endSlot w.length,by omega⟩
    exact continuing h _
  have u := g.resolve_right (by simp [h])
  have e := endIndex w 0
  rw [Nat.add_zero,Nat.add_zero] at e
  rw [show k=endSlot w.length by omega,e,empty h]
  exact Eq.symm (terminal h).1

theorem aligned (w : Word) : Aligned (board w) w := by
  intro k g
  by_cases l : k<stop w.length
  · rw [view,inlineAt l,read,if_pos l]
    exact readEarly w l
  exact lateView _ (by omega) g

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
