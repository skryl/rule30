import Rule30.WatchHeadCanalDilationResidue

/-! The age change subtracts the same number of physical ticks from
the generated contact and from the oscillator loss. In particular,
every contact has exactly the same remaining physical duration. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed elapsed state)
set_option maxRecDepth 4500

variable (n : Nat) (xs : Bits)

def epoch := elapsed program (raw xs (intact n)) (command n xs)
def offset := 2^28*delta n xs
def rate := 2^28*factor xs
def contact := rate xs*epoch n xs
def tempo (n b : Nat) := Bars.tempo n (base b)
def shift := Bars.shift n (base xs.length)+offset n xs
def release := tempo n xs.length-shift n xs
def stamp := Cable.Oscillator.delay (tempo n xs.length)-shift n xs

theorem marked : Mark (state program (raw xs (intact n)) (command n xs)) := by
  rw [generated];exact ⟨rfl,rfl⟩

theorem arrival : launch 0 (raw xs (intact n))+epoch n xs=
    launch (3*command n xs) (targetAt n xs) := by
  have e := (Focus.Path.reaches (p:=program) (path n xs).live).2
  rw [generated] at e
  exact e

theorem transfer : delta n xs+factor xs*epoch n xs=Bars.epoch n (base xs.length) := by
  apply Nat.add_left_cancel (n:=launch 0 (Bars.input (base xs.length) (intact n)))
  rw [←Nat.add_assoc,balance n xs _ (.inl (.inl rfl)),←Nat.mul_add,arrival,label,Bars.arrival]

theorem headTime : offset n xs+contact n xs=Bars.contact n (base xs.length) := by
  rw [offset,contact,rate,Nat.mul_assoc,←Nat.mul_add,transfer,Bars.contact,Tide.period]

theorem phase : 11∣shift n xs :=
  Nat.dvd_add (Bars.phase ..) (Nat.dvd_mul_left_of_dvd (cycles n xs) _)

theorem fits : shift n xs+contact n xs=Bars.prepared n (base xs.length) := by
  rw [shift,Nat.add_assoc,headTime,Bars.prepared,Nat.add_comm]

theorem afterContact : contact n xs<release n xs := by
  have h := Bars.fits n (base xs.length)
  rw [←fits] at h
  rw [release,tempo,Bars.tempo,Cable.Duplex.T];omega

theorem duration : shift n xs+release n xs=tempo n xs.length := by
  apply Nat.add_sub_of_le
  have h := afterContact n xs
  unfold release at h;omega

theorem lossTime : shift n xs+stamp n xs=Cable.Oscillator.delay (tempo n xs.length) := by
  apply Nat.add_sub_of_le
  have := duration n xs
  unfold Cable.Oscillator.delay;omega

theorem lossShift : offset n xs+stamp n xs=Bars.stamp n (base xs.length) := by
  apply Nat.add_left_cancel (n:=Bars.shift n (base xs.length))
  rw [←Nat.add_assoc,←shift,lossTime,Bars.lossTime];rfl

theorem commonLag : stamp n xs-contact n xs=
    Bars.stamp n (base xs.length)-Bars.contact n (base xs.length) := by
  rw [←lossShift,←headTime];omega

end Rule30.SparseTag.Square.Dilation
