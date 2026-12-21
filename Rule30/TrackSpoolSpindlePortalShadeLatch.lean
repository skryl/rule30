import Rule30.TrackSpoolSpindlePortalShadeJunctionPadOrbit

/-!
Finite check for extracting an actual raw window even after the
known input trits run out. All unknown arrivals are left unrestricted.
The same checker handles injected words and the subsequent transitions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}

def band (s : Strip) : Nat → Strip
  | 0 => s
  | t+1 => Range.advance (band s t)

def survey (l : Nat) : Nat → Trace → Nat → Strip
  | w,[],t => band (Range.pack w l) t
  | w,_::_,0 => Range.pack w l
  | w,q::v,t+1 => survey l (Repeat.nextBits q w) v t

def read (s : Strip) (r d w : Nat) :=
  (List.range d).all fun k => (if w.testBit k then s.1 else s.2).testBit (r+k)

theorem stepBand {s : Strip} (h : Range.Inside x n l s) (t : Nat) :
    Range.Inside (steps x t) n l (band s t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

theorem inspect (p : Window x (n+2) (l+2) w.testBit) (h : Future x (n+2) v) (t : Nat) :
    Range.Inside (steps x t) n l (survey l w v t) := by
  induction v generalizing x t w with
  | nil => rw [survey];exact stepBand (Range.inside p) t
  | cons q v ih =>
    cases t with
    | zero => exact Range.inside p
    | succ t =>
      obtain ⟨z,h⟩ := future_cons.mp h
      have e := move p
      rw [z] at e
      rw [survey,Nat.add_comm t 1,steps_add]
      exact ih e h _

theorem see {m : Nat} (u : 2≤n) (p : Window x n (l+2) w.testBit)
    (h : Future x n v) (e : read (survey l w v t) r d m=true) (z : r+d≤l+2) :
    Window (steps x t) (n+r) d m.testBit := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [Nat.add_comm 2 n] at p h ⊢
  intro j l
  have g := inspect p h t (r+j) (by omega)
  have f := List.all_eq_true.mp e j (List.mem_range.mpr l)
  rw [Nat.add_assoc (n+2) r j]
  simp only [fits,Range.readCell] at g
  cases y : m.testBit j <;> simp [y] at f <;> simp [f] at g <;> simp_all

def plate (w d : Nat) (u : Trace) (s : Tape) :=
  Rec.concat w.testBit d (Repeat.unscan u.reverse s)

theorem pass {v' : Trace} (u : 2≤n) (h : Future x n v) (d : drop x n=plate w (l+2) v' s)
    (e : examine l w (trace x n 4) v v'=true) (r : v'.length=t) :
    drop (steps x t) (n+(l+2))=s := by
  obtain ⟨a,c⟩ := Stage.unpack d
  have g := examine_ok u a rfl h e
  rw [Future,r] at g
  rw [Repeat.before,g,c,Repeat.packed]

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
