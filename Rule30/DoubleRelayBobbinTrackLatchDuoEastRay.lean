import Rule30.DoubleRelayBobbinTrackLatchDuoEastLink

/-! Editing a ray at any earlier date, including time zero, causes an
early receipt on every copy of a low command. All strictly earlier
ranks' ordinary moving voltage samples survive this edit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word)

def pin (i t : Nat) : Int := ↑t-↑(offset P v i)
def insert (i t : Nat) := Quiet.Beam.veto (row P v) t (pin P v i t)

theorem at_pin (i n : Nat) : site P v i n=pin P v i (date P v i n) := by
  rw [pin,site,tap];omega

theorem changed (i t : Nat) :
    Rightmost (insert P v i t) (run (row P v) t) (pin P v i t) := by
  exact ⟨by simp [insert,Quiet.Beam.veto],
    fun j l => by simp [insert,Quiet.Beam.veto,Int.ne_of_gt l]⟩

theorem fixed (i : Nat) : insert P v i (tick P v i)=invert P v i := by
  rw [insert,invert,at_pin,date,delay,Nat.mul_zero,Nat.add_zero]

theorem altered_ray (i k : Nat) {t : Nat} (lt : t≤date P v i k) :
    Rightmost (run (insert P v i t) (date P v i k-t)) (run (row P v) (date P v i k))
      (site P v i k) := by
  have z := (changed P v i t).after (date P v i k-t)
  rw [←run_add,Nat.add_sub_of_le lt,
    show pin P v i t+↑(date P v i k-t)=site P v i k by rw [at_pin,pin,pin];omega] at z
  exact z

theorem axis (i k : Nat) {t : Nat} (lt : t≤date P v i k) :
    run (insert P v i t) (date P v i k-t) (site P v i k)=(!samples P v true i) := by
  rw [←copy P v i k]
  exact Bool.eq_not_of_ne (altered_ray P v i k lt).1

theorem intact {i j : Nat} (e : j<i) (k : Nat) {t : Nat} (lt : t≤date P v j k) :
    run (insert P v i t) (date P v j k-t) (site P v j k)=samples P v true j := by
  have u := (gate P v).decreasing (show 3*j+1<3*i+1 by omega)
  rw [tap,tap] at u
  have z := (changed P v i t).after (date P v j k-t)
  rw [←run_add,Nat.add_sub_of_le lt] at z
  exact (z.2 _ (by rw [at_pin,pin,pin];omega)).trans (copy ..)

theorem at_source (i : Nat) :
    Rightmost (insert P v i 0) (row P v) (-(offset P v i:Int)) ∧
    (∀j, j<i → ∀k, run (insert P v i 0) (date P v j k) (site P v j k)=samples P v true j) := by
  have b := changed P v i 0
  rw [run,pin,Int.natCast_zero,Int.zero_sub] at b
  exact ⟨b,fun j e k => intact P v e k (Nat.zero_le _)⟩

theorem linked_ray {i : Nat} (b : samples P v true i=false) (d n : Nat) {t : Nat}
    (l : t≤launch P v i d n) :
    listen P v (insert P v i t) t i d n := by
  apply from_ray P v i d n
  rw [show launch P v i d n=date P v i (index P v i d n) from rfl,axis P v i (index P v i d n) l,b]
  rfl

theorem seeded {H : Prop} (h : Emitter P v H) {i : Nat} (b : samples P v true i=false)
    (d n : Nat) :
    ¬listen P v (row P v) 0 i d n ∧ listen P v (insert P v i 0) 0 i d n :=
  ⟨(linked h b d n).1,linked_ray P v b d n (Nat.zero_le _)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
