import Rule30.DoubleRelayBobbinTrackQuietTrioCode
import Rule30.DoubleRelayBobbinTrackQuietRetry

/-! Three later single-site observations. The waiting variables count
missed slots before each successful observation. The other two sites
and dates are fixed without consulting the first bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def instant (k : Nat) (s : Hands) (z r : Nat) :=
  s.elapsed+2^k*(8189+2*z+8192*r)

def probe (x : Row) (k : Nat) (s : Hands) (d z r : Nat) : Bool :=
  let t := instant k s z r
  run x t (clock.tap (k+1+d)+(t : Int))

def Low (x : Row) (k : Nat) (s : Hands) (a b c : Nat) :=
  probe x k s 2 (near k) a=false ∧
  probe x k s (3+gap k) (2^3*mid k) (a+1+b)=false ∧
  probe x k s 9 (2^5*far k) (a+1+b+1+c)=false

theorem first_later (k : Nat) (s : Hands) (a : Nat) :
    late k (date k s) a < instant k s (near k) a := by
  rw [instant,late,date,Nat.pow_add 2 k 2]
  have t : 2^k+2^k*2^2*a=2^k*(1+4*a) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.add_assoc,t]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

theorem ordered_slots (k : Nat) (s : Hands) (z r v t : Nat) (l : z<4096) (h : r<t) :
    instant k s z r<instant k s v t :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

theorem ordered (k : Nat) (s : Hands) (a b c : Nat) :
    let t := instant k s (near k) a
    let u := instant k s (2^3*mid k) (a+1+b)
    let v := instant k s (2^5*far k) (a+1+b+1+c)
    late k (date k s) a<t ∧ t<u ∧ u<v ∧ v<instant k s (near k) (a+1+b+1+c+1) := by
  have i : near k<96 := (short_ok k 0 2 (.inl rfl)).1
  have j : mid k<96 := (short_ok k 3 (gap k) (gap_ok k)).1
  have m : far k<80 := (far_ok k).1
  exact ⟨first_later _ _ _,ordered_slots _ _ _ _ _ _ (by omega) (by omega),
    ordered_slots _ _ _ _ _ _ (by omega) (by omega),
    ordered_slots _ _ _ _ _ _ (by omega) (by omega)⟩

variable {k : Nat} {s : Hands} {w u : Word}

theorem address (h : synced w u k s) (z r : Nat) :
    age 0 w+instant k s z r=2^(k+1)*(z+number u+4096*(r+1)) := by
  rw [instant,←Nat.add_assoc,h.1,age,Nat.pow_succ,←Nat.mul_add,Nat.mul_assoc]
  congr 1
  omega

theorem physical (h : synced w u k s) {d : Nat} (l : d≤9) (z r : Nat) :
    probe (board w) k s d z r=profile k 0 d (z+number u) := by
  have a : 2^(d+1) ∣ 4096*(r+1) :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : d+1≤12)) (r+1)
  rw [←periodic a]
  change _=clock.row (2^(k+1)*(z+number u+4096*(r+1))) _
  rw [←address h,clock.add,show clock.P=1 by rfl,Nat.one_mul]
  rfl

theorem check (h : synced w u k s) (a b c : Nat) :
    Low (board w) k s a b c ↔ Check k (number u) := by
  rw [Low,physical h (by decide : 2≤9),physical h (by have := gap_ok k;omega : 3+gap k≤9),
    physical h (Nat.le_refl _)]
  rfl

def Test (p : CTS.Program) (m : Nat) (x : Row) (k a b c : Nat) :=
  Low x k (hands p m x k) a b c

theorem linked (p : CTS.Program) (w : Word) (k a b c : Nat) :
    Test p w.length (board w) k a b c ↔ Check k (number (line p w k)) :=
  check (aligned p w k) a b c

theorem resumed (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k a b c : Nat) :
    Low (board w) k (recover p w.length (board w) loss k) (delay loss k+a) b c ↔
      Check k (number (line p w k)) := by
  rw [restored]
  exact linked _ _ _ _ _ _

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
