import Rule30.DoubleRelayBobbinTrackLatchDuoEastIntervention

/-! Clocks and separation for the western packets. For n≥1 the
entire observation interval, including the late low pulse, is far
enough east to allocate fresh positions at subsequent ranks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word)

def index (i d n : Nat) := retry P v i (width P v i d) n
def endAt (i d n : Nat) := launch P v i d n+eta P v i d+2

theorem residues {P : Word} (t : Tuned P) (v : Word) (i d n : Nat) :
    launch P v i d n%1048576=1 ∧ launch P v i d n%7=tick P v i%7 :=
  ⟨lattice t ..,mod7 ..⟩

theorem location (i d n : Nat) :
    anchor P v i d n+2<site P v i (index P v i d n) := by
  have := radius P v i
  rw [anchor,lag,site,tap]
  change _< -(↑(offset P v i):Int)+↑(launch P v i d n)
  omega

theorem large (i d : Nat) {n : Nat} (l : 0<n) :
    width P v i d < index P v i d n := by
  have b := (interval P v i (width P v i d) n).1
  exact Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1<2))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ l) b)

theorem scale (i d : Nat) {n : Nat} (l : 0<n) :
    width P v i d < stepSize P v i*index P v i d n := by
  have := radius P v i
  exact Nat.lt_of_lt_of_le (large P v i d l) (Nat.le_mul_of_pos_left _ (by omega))

theorem spend (i d n : Nat) :
    launch P v i d n=tick P v i+28*(stepSize P v i*index P v i d n) := by
  rw [launch,instant,date,delay,Nat.mul_assoc]
  rfl

theorem east (i d : Nat) {n : Nat} (l : 0<n) :
    ↑(tick P v i+27*(stepSize P v i*index P v i d n)) < post P v i d n := by
  have u := scale P v i d l
  rw [width] at u
  rw [post,anchor,spend];omega

theorem positive (i d : Nat) {n : Nat} (l : 0<n) : 0<post P v i d n := by
  have := east P v i d l; omega

theorem limit (i d : Nat) {n : Nat} (l : 0<n) :
    endAt P v i d n<tick P v i+29*(stepSize P v i*index P v i d n) := by
  have u := scale P v i d l
  rw [width,lag] at u
  have := distance P v i d
  rw [endAt,spend];omega

theorem same (i d : Nat) {n m : Nat} (l : n<m) :
    (endAt P v i d n:Int)<post P v i d m := by
  have b := radius P v i
  have u := distance P v i d
  have z : index P v i d n+2^(width P v i d) ≤ index P v i d m := by
    unfold index retry
    rw [Nat.add_assoc,←Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
  have x := Nat.mul_le_mul_left (stepSize P v i) z
  have y := Nat.le_mul_of_pos_left (2^(width P v i d)) (by omega : 0<stepSize P v i)
  have a := Nat.lt_pow_self (n:=width P v i d) (by decide : 1<2)
  rw [Nat.mul_add] at x
  rw [width,lag] at a
  rw [endAt,post,anchor,spend,spend,lag]
  unfold width lag at x y
  omega

variable {P v} {H : Prop} {i j n m d r : Nat}

theorem separated (h : Emitter P v H) (l : i<j) (a : 0<n) (b : 0<m)
    (u : index P v i d n≤2*index P v j r m) :
    (endAt P v i d n:Int)<post P v j r m := by
  have p := rising h l
  have x := limit P v i d a
  have y := east P v j r b
  have s := Nat.mul_le_mul_left (stepSize P v i) u
  rw [Nat.mul_left_comm] at s
  have t := Nat.mul_le_mul_right (index P v j r m) (growth P v l)
  rw [Nat.mul_assoc] at t
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
