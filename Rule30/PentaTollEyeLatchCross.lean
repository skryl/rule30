import Rule30.PentaTollEyeLatchLink

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Routing.Op (LeftEq)
open Rule30.Diagonal.Packets.Spatial (cone)
set_option maxRecDepth 5000
variable {x y : Row} {q b : Bool}

/-- The left half-line at the end of a cone is insensitive to the
right of that cone if its first two moving cells always agree. -/
theorem boundary (c : Int) (k : Nat)
    (h : ∀i<c,x i=y i)
    (g : ∀t<k,∀i : Nat,i<2 → run x t (c+↑t+↑i)=run y t (c+↑t+↑i)) :
    ∀i<c+↑k,run x k i=run y k i := by
  induction k with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero]
    exact h
  | succ k ih =>
    intro i e
    have same (j : Int) (l : j<c+↑k+2) : run x k j=run y k j := by
      by_cases a : j<c+↑k
      · exact ih (fun t s => g t (by omega)) j a
      have m := g k (by omega) (j-(c+↑k)).toNat (by omega)
      rwa [show c+↑k+↑(j-(c+↑k)).toNat=j by omega] at m
    rw [run,run,step,step,same (i-1) (by omega),same i (by omega),same (i+1) (by omega)]


def edit (x : Row) := flip (run x 69193) 220
def witness (x : Row) := run (edit x) 344

theorem earlier (x : Row) : ∀j : Int,j< -69537 → run x 69537 j=witness x j := by
  intro j l
  rw [show 69537=69193+344 by decide,run_add,witness]
  let a := j-344
  have e : ∀i : Nat,i≤2*344 → run x 69193 (a+↑i)=edit x (a+↑i) := by
    intro i k
    rw [edit,flip,if_neg (by unfold a;omega)]
  have h := cone (t:=344) e
  rwa [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,
    show a+↑(344:Nat)=j by unfold a;omega] at h

theorem halves {c d : Nat} (g : ∃a b',seals 69537 c d a b'=true)
    (u : Packet.Has x (-69537) 139082 c) (v : Packet.Has y (-69537) 139082 d)
    (t : Nat) (s : t<69537) (i : Nat) (l : i<2) :
    run x t (-69537+↑t+↑i)=run y t (-69537+↑t+↑i) := by
  obtain ⟨_,_,z⟩ := g
  exact (u.after (m:=2) t (by omega) i l).symm.trans
    ((commonBits z s i l).trans (v.after (m:=2) t (by omega) i l))

end Rule30.Penta.Toll.EyeLatch
