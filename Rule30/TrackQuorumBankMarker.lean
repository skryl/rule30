import Rule30.TrackQuorumBankCheck

/-! On a genuine opening the previous meter's end address must
now hold the westernmost one. This is also a consistency check
on the newest sample. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def marker (p : CTS.Program) (f : Stream) (t : Nat) :=
  let d := Probe.top (Probe.record (restore p f) (t-1)) (t-1)
  (Probe.record (restore p f) t d).1

def verified (p : CTS.Program) (f : Stream) (t : Nat) :=
  alarm p f t ∧ marker p f t=true

variable {p : CTS.Program} {P v : Word} {f g : Stream} {s n t m : Nat}

theorem through (u : Probe.Slice) (n : Nat) : Probe.top u n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Probe.top];split <;> omega

theorem inject (u : Probe.Slice) (a b : Probe.Pair) (d : Nat)
    (e : (Probe.sweep a u d).1=(Probe.sweep b u d).1) : a.1=b.1 := by
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [Probe.sweep,Probe.sweep,Probe.gate,Probe.gate] at e
    exact ih ((show ∀x y z : Bool,(x ^^ z)=(y ^^ z) → x=y by decide) _ _ _ e)

theorem sensitive (a : ∀u,u<t → f u=g u) (h : marker p f t=marker p g t) :
    f t=g t := by
  cases t with
  | zero => exact h
  | succ t =>
    let d := Probe.top (Probe.record (restore p g) t) t
    have b : d≤t+1 := Nat.le_trans (through _ _) (Nat.le_succ _)
    have q := stored (p:=p) (t:=t) (f:=f) (g:=g) (fun i l => a i (by omega))
    rw [marker,marker,Nat.add_sub_cancel,q] at h
    change (Probe.record (restore p f) (t+1) d).1=(Probe.record (restore p g) (t+1) d).1 at h
    rw [Probe.record,Probe.record] at h
    dsimp only at h
    rw [if_pos b,if_pos b,q] at h
    exact inject _ _ _ _ h

theorem detected (a : ∀u,u<t → f u=g u) (b : f t≠g t) (z : verified p f t) :
    ¬verified p g t := fun h => b (sensitive a (z.2.trans h.2.symm))

theorem atEdge {x : Row} (e : Center.Edge x (-↑m))
    (l : m<t) (b : t%2=0) (c : m%2=0) :
    let d := Probe.top (Probe.record (Probe.signal x) (t-1)) (t-1)
    (Probe.record (Probe.signal x) t d).1=true := by
  have k : Probe.size (t-1) m≤t-1 := by unfold Probe.size;omega
  have q : -(↑(Probe.size (t-1) m):Int)=-(↑m:Int)-↑(t-Probe.size (t-1) m:Nat) := by
    unfold Probe.size;omega
  dsimp only
  rw [Probe.top_at (Probe.occupied e (by omega)) (Probe.bound e) k,
    Probe.raw x (by omega),q]
  exact (e.after _).1

theorem strict (p : CTS.Program) (w : Word) : Probe.extent p w<Clock.boot p w.length := by
  have a := Nat.mul_le_mul_left (period p) (TrackLyric.West.size w)
  have b := positive p
  have d := Nat.le_mul_of_pos_right (period p) (Nat.pow_pos (n:=w.length) (by decide : 0<8))
  rw [Probe.extent,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,←period,
    Clock.boot,Nat.mul_add (period p) 1,Nat.mul_one,←Nat.mul_assoc (period p)]
  omega

theorem genuine (a : alarm (Shape.table P)
    (sample ((Queue.code (Shape.table P)).row (true::v))) t) :
    marker (Shape.table P) (sample ((Queue.code (Shape.table P)).row (true::v))) t=true := by
  obtain ⟨k,o,_⟩ := actual a
  obtain ⟨i,n,h,r,_⟩ := (aligned ..).mp a
  obtain rfl := (Probe.learned ..).mp h
  rw [marker,pair]
  exact atEdge (Probe.edge ..) (by have := strict (Shape.table P) (true::v);omega)
    (Probe.evenTick o) (by unfold Probe.extent;omega)

end Rule30.TrackQuorum.Bank
