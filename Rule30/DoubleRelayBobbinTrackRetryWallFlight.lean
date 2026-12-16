import Rule30.DoubleRelayBobbinTrackRetryWallAlarm

/-! The selected samples occur strictly after the command cells have
been generated. Every used decision bit travels on its original ray,
including the first generated command at the unknown boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (n : Nat)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => Rail.record p X
local notation "T" => Sparse.Single.record p 0 w n
local notation "U" => visit p (run X)
local notation "S" => Rail.Seek.memory p F
local notation "A" => Rail.Double.reg p Rail.Double.simple F n

theorem opening (h : w.length≤n) : elapsed p w n=(Q).P*T := by
  have z := Sparse.Single.layout p 0 w n
  rw [Sparse.Single.learned,List.take_of_length_le h,Nat.sub_eq_zero_of_le h,List.drop_zero] at z
  have y := Sparse.Single.layout_late p w n h
  have e : T=Sparse.Single.cursor p (Sparse.actual p w n) :=
    Nat.add_right_cancel (z.2.trans y.2.symm)
  rw [e,Sparse.Single.cursor,Sparse.actual,Nat.mul_div_cancel' (Sparse.Single.divisible p w n)]

variable (c : Channel)
local notation "I" => index (3*n) c
local notation "K" => D I
local notation "E" => Sparse.emission p w n c
local notation "J" => Sparse.site p w n c
local notation "B" => first p (U K)
local notation "Y" => stream p (run X)

theorem gap (h : w.length≤n) (valid : c=.head ∨ c=.late) : E<B := by
  have et := (Rail.Seek.target p w n c valid).1
  rw [←projected] at et
  change recover p (U K).date=T at et
  have v := restored p (U K).date
  rw [et,(Rail.Seek.unpack p w n).1] at v
  have y := (Sparse.Single.size p 0 w n).2
  rw [Sparse.Single.learned] at y
  have b : due (3*n) c≤2^(3*n)*3 := by cases c <;> simp [due] <;> omega
  have d := Nat.pow_le_pow_right (by decide : 0<2) (show 3*n≤3*n+3*(n*Sparse.largest p) by omega)
  have a : T+due (3*n) c<extent p (U K).date := by
    rw [extent,←v,capacity,width,Nat.pow_add _ _ 6]
    omega
  have l : extent p (U K).date≤reserve p (U K).date :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Sparse.emission,opening p w n h,←Nat.mul_add,first]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le a l)
    ((Q).e.positive _)) (Nat.le_add_right ..)

theorem reception (h : w.length≤n)
    (need : c=.head ∨ (c=.late ∧ F (Rail.Double.time p Rail.Double.simple n A .head)=true)) :
    E<B ∧ site p (run X) B=J+↑(B-E:Nat) ∧ Y B=run X E J := by
  have valid : c=.head ∨ c=.late := need.imp_right And.left
  have a := gap p w n c h valid
  obtain ⟨u,v,r⟩ := Rail.Seek.target p w n c valid
  have g := direct p w (U K)
  dsimp only at g
  rw [projected,u,v,r,Rail.Seek.time] at g
  have y := (Rail.Double.received w (Rail.Double.available p) h c need).2.2.1
  obtain ⟨l,b,d⟩ := between p (run X) K
  have m := interval_index p (run X) (Nat.le_of_lt l) (Nat.lt_trans b d)
  refine ⟨a,?_,?_⟩
  · rw [site,m,Sparse.site,←Queue.Diagonal.position]
    omega
  rw [stream,site,m]
  exact g.trans y

theorem carried (h : w.length<n) (valid : c=.head ∨ c=.late) :
    E<B ∧ ray (run X) K B=run X E J := by
  obtain ⟨u,v,r⟩ := Rail.Seek.target p w n c valid
  have g := direct p w (U K)
  dsimp only at g
  rw [projected,u,v,r,Rail.Seek.time] at g
  exact ⟨gap p w n c (Nat.le_of_lt h) valid,
    g.trans (Rail.Double.documented w (Rail.Double.available p) h c).2.2.1⟩

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
