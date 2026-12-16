import Rule30.DoubleRelayBobbinTrackRetryTickRun

/-! Beyond the original input, the decision signal is already in
flight at the first contact. A single change at emission reaches
that same contact and selects a different next time and site. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (n : Nat) (c : Channel)
local notation "Q" => Queue.panel p
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => Rail.record p X
local notation "A" => Rail.Double.reg p Rail.Double.simple F n
local notation "B" => Rail.Double.time p Rail.Double.simple n A c
local notation "T" => Sparse.Single.record p 0 w n
local notation "I" => index (3*n) c
local notation "K" => Queue.Diagonal.date p I
local notation "E" => Sparse.emission p w n c
local notation "S" => round p (run X) K
local notation "Y" => Wall.changed p w n c

theorem target (v : c=.head ∨ c=.late) :
    (S).u.value=T ∧ (S).u.channel=c ∧ (S).u.rank=I := by
  rw [projected]
  exact Rail.Seek.target p w n c v

theorem after (h : w.length≤n) (v : c=.head ∨ c=.late) : E<first p S := by
  obtain ⟨a,_,r⟩ := target p w n c v
  obtain ⟨b,d⟩ := valid p (run X) K
  rw [a] at b
  rw [r,twice,twice] at d
  have g : (Q).P≤Rail.unit p I := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have l : due (3*n) c≤Rail.unit p I := by
    have m : 2^I≤Rail.unit p I := Nat.le_mul_of_pos_left _ ((Q).e.positive _)
    apply Nat.le_trans _ m
    cases c <;> simp [index,due,Nat.pow_add] <;> omega
  rw [Sparse.emission,Wall.opening p w n h,←Nat.mul_add]
  have u := Nat.mul_lt_mul_of_pos_left
    (show T+due (3*n) c<2^(S).m by omega) (show 0<(Q).P from (Q).e.positive _)
  have z := Nat.mul_le_mul_right (2^(S).m) (show (Q).P≤2^(S).m by omega)
  have y : 2^(S).m*2^(S).m≤first p S := by
    have f := lower (S).m false (code (S).u false) (phase p (S).u)
    rw [base,show 1+false.toNat=1 by rfl,Nat.mul_one] at f
    exact f
  exact Nat.lt_of_lt_of_le u (Nat.le_trans z y)

theorem raw (v : c=.head ∨ c=.late) : x p (run X) K S=F B := by
  obtain ⟨a,b,r⟩ := target p w n c v
  rw [early_value w (valid p (run X) K) (by rw [r]),a,b,r,Rail.Seek.time]
  rfl

theorem received (h : w.length≤n)
    (need : c=.head ∨ (c=.late ∧ F (Rail.Double.time p Rail.Double.simple n A .head)=true)) :
    let q := point p (run X) (2*K)
    E<q.date ∧ q.site=Sparse.site p w n c+↑(q.date-E:Nat) ∧
      run X q.date q.site=run X E (Sparse.site p w n c) := by
  have v : c=.head ∨ c=.late := need.imp_right And.left
  have l := after p w n c h v
  rw [(pair p (run X) K).1]
  refine ⟨l,?_,(raw p w n c v).trans (Rail.Double.received w (Rail.Double.available p) h c need).2.2.1⟩
  dsimp only
  rw [Sparse.site,←Queue.Diagonal.position]
  omega

theorem unchanged {k : Nat} (l : k≤K) : round p Y k=round p (run X) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have r (t : Nat) : ray Y k t=ray (run X) k t := Wall.ahead p w n c l t
    rw [round,round,ih (by omega)]
    simp only [output,second,y,x,r]

theorem changed_bit (h : w.length≤n) (v : c=.head ∨ c=.late) :
    x p Y K S=(!x p (run X) K S) :=
  Wall.flip p w n c (Nat.le_of_lt (after p w n c h v))

theorem changed_pair (h : w.length≤n) (v : c=.head ∨ c=.late) :
    y p Y K S=(!y p (run X) K S) := by
  have g := valid p (run X) K
  have a : K=Queue.Diagonal.date p (S).u.rank := by rw [(target p w n c v).2.2]
  have l : E<second p Y K S :=
    Nat.lt_trans (after p w n c h v) (ordered g _)
  have r : ray (run X) K (second p Y K S)=ray (run X) K (second p (run X) K S) :=
    (tail w g (Nat.le_of_eq a) _).trans (tail w g (Nat.le_of_eq a) _).symm
  exact (Wall.flip p w n c (Nat.le_of_lt l)).trans (congrArg Bool.not r)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
