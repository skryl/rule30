import Rule30.ForwardLoomPairFlip

/-! A diagnostic starts a separate Rule 30 orbit after the edit.
The test remains the same all-time detector, even in this trial. -/
namespace Rule30.ForwardLoom.PairRead
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (Tape Packet Op State coast duration front)
open Toggle (atSite)

variable {x : Row} {b : State} {n k : Nat}

theorem remaining (h : Packet (run x (78*k)) (coast n) b) (e : k≤n) :
    Prefix.alarm.eventually (Toggle.join x (78*k+26*coast n)) ↔ b=.first := by
  have q : Packet (run x (78*k)) (2*(103*n)) b := by
    rw [show 2*(103*n)=coast n by dsimp [coast];omega]
    exact h
  have p (s : Nat) (hs : s<78*k+26*coast n) :
      Toggle.Clear (run x s) (78*k+26*coast n-s) := by
    intro i hi
    by_cases g : s<78*k
    · have a := h.1
      rw [show 78*k=s+(78*k-s) by omega,run_add] at a
      rw [Back.past a i (by dsimp [atSite,site,coast];omega),Toggle.plain]
      apply same
      dsimp [coast,atSite,site]
      omega
    have y := q.walk.2 (s-78*k) (by dsimp [coast] at hs;omega)
    rw [←run_add,show 78*k+(s-78*k)=s by omega,
      show 52*(103*n)-(s-78*k)=78*k+26*coast n-s by dsimp [coast];omega] at y
    exact y i hi
  have r := q.walk.1.receive
  rw [←run_add,show 78*k+52*(103*n)=78*k+26*coast n by dsimp [coast];omega] at r
  rw [Prefix.hears]
  by_cases a : b=.first
  · refine iff_of_true ?_ a
    exact ⟨78*k+26*coast n+16,by rw [run_add,(Toggle.deliver p).1];exact (r.1 a).1⟩
  exact iff_of_false (Toggle.delivered p (r.2 a)) a

def trial (u v : Tape) (s : State) :=
  let i := atSite (front (coast (u++v).length) v)
  Copy.flip (run (Switch.row (u++v) s) (78*u.length)) (i+2)

private theorem gate (x : Row) (v : Int) (d : Nat) (hi : Toggle.ray d<v) :
    Copy.flip (Toggle.join x d) v=Toggle.join (Copy.flip x v) d := by
  funext i
  simp only [Copy.flip,Toggle.join]
  split <;> split <;> first | rfl | omega

theorem trialResult (u v : Tape) (s : State)
    (f : ∃ w : Tape, v=.swap::w) (g : u.foldl Switch.act s≠.first) :
    Prefix.alarm.eventually (trial u v s) ↔
      v.foldl Switch.act (other (u.foldl Switch.act s))=.first := by
  obtain ⟨w,rfl⟩ := f
  let l := (u++(.swap::w)).length
  have len : l=u.length+(w.length+1) := by simp [l]
  have z := Switch.packet (Switch.base (u++(.swap::w))) s
  obtain ⟨y,a,r⟩ := Switch.process (n:=coast l) (w:=.swap::w) u z
  have d : 78*u.length≤duration l := by dsimp [duration];omega
  have t := Toggle.countdown d (fun j hj => Switch.before (w:=u++(.swap::w)) z j (Nat.lt_of_lt_of_le hj d))
  rw [r,show duration l-78*u.length=78*(w.length+1)+26*coast l by dsimp [duration];omega] at t
  dsimp only [trial,Switch.row,Switch.planted]
  unfold l at t
  rw [t,gate _ _ _ (by dsimp [Toggle.ray,atSite,site];omega)]
  exact remaining (moved a g) (by omega)

end Rule30.ForwardLoom.PairRead
