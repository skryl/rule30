import Rule30.MotorEchoSeed

/-!
The two preparations compose within one finite strip. The station
sees the ordinary plate throughout all complete counter steps.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Rotor.Front (shift)
open Rotor.Front.Pair
open Signal (heard matchAt delay plateQuiet)

variable (p : Program) (n d t c : Nat)

theorem room : Room (port n t) t := by
  unfold Room head port ray anchor
  omega

theorem western (i : Int) (lt : i<820*↑n+↑t+12) :
    seed p n d t c i=wall 0 i := by
  let j := head (port n t) t
  have w : ∀ k<j-42*↑(t+1:Nat),
      goal p n d t k=wall (j-25*↑(t+1:Nat)) k := by
    intro k hk
    rw [goal,if_pos (by unfold j head at hk;omega)]
    exact lower (x:=prelude (clock n d t) (port n t) t) (c:=clock n d t) (r:=port n t)
      (t:=t) (fun _ _ => rfl) _ hk
  have z := Back.lower (behind p n d t) w i (by unfold j head port ray anchor;omega)
  rw [seed,if_pos (by unfold ray anchor;omega),block,z]
  unfold wall base
  rw [show (i-(j-25*↑(t+1:Nat)-25*↑(820*n:Nat)))%137=(i-0)%137 by
      unfold j head port ray anchor;omega]

theorem quiet (u : Nat) (le : u≤820*n+t) : ¬matchAt (seed p n d t c) u := by
  have q (k : Nat) (bound : k≤u+11) : run (seed p n d t c) k 0=run (wall 0) k 0 :=
    light_cone (fun i _ hi => western p n d t c i (by omega))
  rintro ⟨a,b,s⟩
  exact plateQuiet _ u ⟨(q _ (by omega)).symm.trans a,(q _ (by omega)).symm.trans b,
    (q _ (by omega)).symm.trans s⟩

theorem signal {b : Bool} (hd : 1≤d)
    (h : Drive (lastRow p n d t c) (clock n d t) (port n t) t b) :
    heard (seed p n d t c) ↔ b=true := by
  have q := detection (restored p n d t c hd) h (room n t)
  constructor
  · rintro ⟨u,hit⟩
    have ge : 820*n≤u := Nat.le_of_not_gt fun lt => quiet p n d t c u (by omega) hit
    apply q.mp
    refine ⟨u-820*n,(delay _ _).mp ?_⟩
    rw [Nat.add_sub_of_le ge]
    exact hit
  intro e
  obtain ⟨u,hit⟩ := q.mpr e
  exact ⟨820*n+u,(delay _ _).mpr hit⟩

def size := (start n d t+Compass.gap (extent c)+31).toNat

def encode := box (seed p n d t c) (size n d t c)

theorem encoded : machine.row (encode p n d t c)=seed p n d t c := by
  apply boxed (fun i hi => western p n d t c i (by omega))
  intro i hi
  unfold size at hi
  have gap := Compass.gap_nonneg (extent c)
  rw [seed,if_neg (by unfold start at hi;omega),above,shift]
  exact source.right p c _ (by omega)

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
