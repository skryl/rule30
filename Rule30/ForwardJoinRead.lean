import Rule30.ForwardJoinContact

/-!
If the two probes reach the same right ray, signal on arrival
or a single tick later. Every earlier tick is silent while
the moving front remains strictly above the marker.
-/
namespace Rule30.ForwardJoin
open Rotor.Front.Pair.Compass
open CTS (Program)
open ForwardBounce (Desk)
open ForwardRhythm (Hit Read width)
open ForwardEdge (At)
open ForwardLocal (now)
open ForwardWitness (walk finish bits across)

def delta (e : Hit) := if e.port.pose.scene 0 then 1 else 0

variable {p : Program} {d O j n t h T : Nat} {x : Desk} {e : Hit} {i : Int}

theorem close (v : Read d x (width d n) e) (k : At p O e.port j T) :
    let s := walk x e+delta e
    delta e≤1 ∧ s≤finish d x e ∧
      cross (now d x+s) (swept x e s) e.port.pose.lag (bits x e s).2 := by
  have l := ForwardWitness.long_pos v
  have c := v.1.2.count
  by_cases a : e.port.pose.scene 0=true
  · rw [delta,if_pos a]
    dsimp only
    rw [crosses,bits,if_neg (by omega),Nat.add_sub_cancel_left]
    refine ⟨by decide,by unfold finish across;omega,by unfold swept walk;omega,?_⟩
    simp [ForwardBeat.raw,flip k,a]
  rw [delta,if_neg a]
  dsimp only
  rw [Nat.add_zero,crosses,swept_end v,ForwardWitness.walkEnd v]
  refine ⟨by decide,by unfold finish across;omega,rfl,?_⟩
  simpa [ForwardBeat.raw,Ruler.origin] using a

theorem scan (v : Read d x (width d n) e) (k : At p O e.port j T)
    (l : e.port.pose.lag=h) : Scan d x e h := by
  rw [←l]
  exact ⟨_,(close v k).2⟩

theorem early (k : e.port.pose.lag<h) : ¬Scan d x e h := by
  rintro ⟨_,_,f⟩
  have := (crosses.mp f).1
  unfold swept at this
  omega

theorem first (v : Read d x i e) (l : e.port.pose.lag=h)
    (a : t<walk x e+delta e) :
    ¬cross (now d x+t) (swept x e t) h (bits x e t).2 := by
  intro f
  obtain ⟨b,c⟩ := crosses.mp f
  by_cases w : t<walk x e
  · unfold swept at b
    unfold walk at w
    omega
  unfold delta at a
  split at a
  · rename_i k
    rw [show t=walk x e by omega] at c
    have j : bits x e (walk x e)=ForwardBeat.raw e.port.pose 0 := by
      rw [bits,if_pos (Nat.le_refl _)]
      simp only [ForwardBeat.raw,walk,ForwardWitness.seek v.1.2]
    rw [j] at c
    simp [ForwardBeat.raw,Ruler.origin,k] at c
  omega

end Rule30.ForwardJoin
