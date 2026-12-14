import Rule30.TransitRippleMachine
import Rule30.WatchHeadCarry

/-!
The same sparse rays carry the unbounded word at every phase of
the eight commands. The ray addresses come from the finite search
in HeadContact.Train. Only the three control cells and the two
working digits need to be observed to choose a code.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open HeadContact (Train)
open Ruler.Tapped.Flow (Bits Digital)
open Arithmetic (Tape Agree)

private def railOf (r : Low) (on : r.active=true) : Train where
  seed := r.seed
  site := 15
  period := 1024
  active := by decide
  start := by
    obtain ⟨d,e,c⟩ := r.ready.borrow.mp on
    refine ⟨d,fun j l => ?_⟩
    rcases show j=14 ∨ j=13 ∨ j<13 by omega with rfl|rfl|h
    · exact e
    · exact c
    simp [Low.seed,show ¬13≤j by omega]
  ready := by
    have a := r.ready.iter 8
    rw [Low.eight] at a
    exact fun i hi => a i (by omega)

def Low.rail (q : Low) := railOf q.root q.live

def window (q : Low) (t : Nat) : Bits :=
  fun k i => frame (State.mk q k).encode t (q.rail.ray i)

def sample (q : Low) (x : Row) : Tape := fun i => x (q.rail.ray i)

variable (q : Low)

theorem Low.same : q.next.rail=q.rail := by
  have eq {a b : Low} (e : a=b) (u : a.active=true) (v : b.active=true) :
      railOf a u=railOf b v := by subst a;rfl
  exact eq q.stable _ _

theorem Low.rays : Front.Rays q.root.seed 1024 q.rail.ray := by
  intro i
  let e := q.rail
  have h : Rightmost (e.phase (2^i*1)) e.seed (e.ray i) := by
    refine ⟨?_,e.armed i 1⟩
    have := (e.bounds i).1
    rw [e.value,e.start.2 _ (by unfold Train.ray;omega)]
    decide
  rw [Nat.mul_one] at h
  exact h

theorem Low.below (i : Nat) : q.rail.ray i<13 := by
  have h := q.root.ready.iter 8
  rw [Low.eight] at h
  have ne : frame q.root.seed (128*8) (q.rail.ray 0)≠q.root.seed (q.rail.ray 0) :=
    (q.rays 0).1
  have a : q.rail.ray 0<13 := Int.lt_of_not_ge (fun le => ne (h _ le))
  have b := q.rays.upper i
  omega

theorem window.digital (t : Nat) : Digital (window q t) := by
  intro i k
  have h : Rightmost (State.mk q (k+2^i)).encode (State.mk q k).encode (q.rail.ray i) := by
    simp only [State.encode,State.offset]
    rw [show 128*(8*(k+2^i)+q.phase)=128*(8*k+q.phase)+1024*2^i by omega]
    exact q.rays.shift i _
  exact (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ (Ruler.front h t).1

theorem window.load (t m : Nat) (w : Tape) :
    ∃ k<2^m, ∀ u, Agree m (sample q (frame (State.mk q (k+2^m*u)).encode t)) w :=
  Lag.assign (window.digital q t) m w

theorem window.decode (t k m : Nat) :
    Post.decode (window q t) (sample q (frame (State.mk q k).encode t)) m=k%2^m :=
  Post.decode.current (window.digital q t) m k

theorem window.zero (k : Nat) : window q 0 k=sample q (State.mk q k).encode := by
  funext i
  rw [window,Ruler.origin,sample]

/-- At any active launch the entire row is also a launch of the
nearest-one scanner with exactly the current upper count. -/
theorem State.aligned (s : State) (h : s.q.active=true) :
    s.encode=s.q.rail.install s.y := by
  change frame s.q.root.seed (128*(8*s.y+s.q.phase))=frame s.q.root.seed (1024*(s.y+1))
  rw [s.q.carry.mp h,show 128*(8*s.y+8)=1024*(s.y+1) by omega]

end Rule30.Transit.Ripple
