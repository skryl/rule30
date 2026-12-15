import Rule30.CompassAxleAlarm

/-!
One denominator covers each displayed velocity and both gate
tests. Each displacement can therefore be implemented by one site
moving at speed at most one and a bounded remainder. No return
tests equality to another walker. Command times strictly increase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (data budget body production)
open CTS (Program Config)
open ForwardLocal (now)
open ForwardSlice (device)
open ForwardTandem (item)
open ForwardRhythm (Read Hit)
open ForwardBounce (Desk coast)
open Winch (Trip)

def denominator (d : Nat) : Int := 392*↑(budget d 1)*2

theorem room (d : Nat) : 16*2^d≤budget d 1 := by
  have h : 2^d≤Tally.period d := by
    cases d with
    | zero => decide
    | succ d =>
      rw [Tally.period,HeadBoundary.power,show d.succ+2-3=d by omega,Nat.pow_succ']
      exact Nat.le_refl _
  rw [budget,Nat.mul_one,show 2^4=16 from rfl]
  omega

theorem available (d : Nat) : 5794+128*↑(2^d:Nat)≤denominator d := by
  have := Nat.two_pow_pos d
  have := room d
  unfold denominator
  omega

theorem velocity (p : Program) (k : Nat) (bit : Bool) (x v : Int)
    (a : -512≤v) (b : v≤5794+64*↑(body (item (device p) (Queue.phase p k).val bit))) :
    let C := denominator (data p).length;
    -1≤(x+v)/C-x/C ∧ (x+v)/C-x/C≤1 ∧ 0≤(x+v)%C ∧ (x+v)%C<C := by
  have g := Queue.enough p (Queue.phase p k)
  have z : Queue.width p≤(data p).length := by
    rw [Queue.length]
    exact Nat.le_mul_of_pos_right _ p.positive
  have l := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=Queue.signals (p.rules (Queue.phase p k))))
    (Nat.pow_le_pow_right (by decide : 0<2)
      (show (Queue.signals (p.rules (Queue.phase p k))).log2+1≤(data p).length by omega))
  rw [ForwardTandem.instruction,production] at b
  unfold Queue.signals at l
  have k0 : 0≤(2:Int)^(data p).length := Int.pow_nonneg (by decide)
  have := available (data p).length
  refine Winch.speed x v (by omega) (by omega) ?_
  cases bit <;> simp [body] at b <;> omega

theorem update (d : Nat) (x v : Int) :
    let C := denominator d
    (x+v)/C=x/C+(x%C+v)/C ∧ (x+v)%C=(x%C+v)%C :=
  Winch.update x v (by unfold denominator;have := positive d;omega)

theorem origin (d : Nat) (x : Int) :
    x=0 ↔ x/denominator d=0 ∧ x%denominator d=0 := Winch.origin ..

theorem fractional (d : Nat) (x c : Int) (h : c=392 ∨ c=196) :
    gate (budget d 1) c x ↔ gate (budget d 1) c (x%denominator d) := by
  have u : c*↑(budget d 1)*2 ∣ denominator d := by
    rcases h with rfl|rfl
    · exact Int.dvd_refl _
    exact ⟨2,by unfold denominator;omega⟩
  rw [gate,gate,Int.emod_emod_of_dvd x u]

variable {p : Program} {s t : State} {O d : Nat} {a : Desk} {i : Int}
  {c : Config p} {e : Hit}

theorem ReadTrip (m : Read d a i e) (h : 0<e.long) : Trip d a (e.out d) := by
  refine Winch.trip ?_ m.1.2.count
  simp only [Hit.out,coast,m.1.1]
  omega

theorem Command.moves (g : Tracks O s c) (f : Command (data p).length (device p) s t) :
    Trip (data p).length s.pair t.pair ∧
      now (data p).length s.pair<now (data p).length t.pair := by
  obtain ⟨e,_,i,_,j,_⟩ := f
  obtain ⟨_,_,_,_,_,h⟩ := g
  have u : 0<e.long := by
    cases q : c.tape with
    | nil =>
      rw [q] at h
      obtain ⟨_,r,_,k,_⟩ := h.drain
      rw [i.unique r,k]
      exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    | cons b w =>
      rw [q] at h
      obtain ⟨_,r,_,k,_⟩ := h.pop
      rw [i.unique r,k]
      exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have r := ReadTrip i u
  have l : Trip (data p).length s.pair t.pair :=
    Winch.trip (Nat.lt_of_lt_of_le r.1 j.moves.1) (Nat.le_trans r.2.1 j.moves.2)
  exact ⟨l,l.later⟩

end Rule30.Rotor.Front.Pair.Compass.Axle
