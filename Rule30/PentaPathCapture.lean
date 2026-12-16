import Rule30.PentaPathWindow

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

theorem slots (c p : CTS.Program) (w : Word) (n : Nat) (b : Bool) :
    ∃h,photo c p w n b=quantum c w n*(2*h+b.toNat)+1 := by
  have := budget c p w n
  obtain ⟨h,e⟩ := multiple
    (show exponent c w n<level c p w n*level c p w n by omega)
  exact ⟨h,by rw [photo,snap,e,quantum,Nat.mul_add]⟩

/-- Warning. Both samples exist on every input, with predetermined values. -/
theorem both (c p : CTS.Program) (w : Word) (n : Nat) (b : Bool) :
    trace (seed c p w) (photo c p w n b)=b := by
  obtain ⟨_,a,z⟩ := inside c p w n b
  obtain ⟨h,e⟩ := slots c p w n b
  rw [trace,site,focus (Nat.le_of_lt a) z,shifted,level,e]
  rw [show ∀(t d o : Nat), (t:Int)-↑(o+d)+↑o= -↑d+↑t by intros;omega]
  change Ruler.frame _ _ (-↑(depth c w n))=b
  rw [carrier]
  cases b <;> simp [Bool.toNat] <;> omega

def choice (c p : CTS.Program) (w : Word) (n : Nat) :=
  decide (((headDate c p w n-1)/quantum c w n)%2=1)

def capture (c p : CTS.Program) (w : Word) (n : Nat) :=
  photo c p w n (choice c p w n)

theorem leak (c p : CTS.Program) (w : Word) (n : Nat) :
    choice c p w n=Observer.bit c p w n := by
  rw [raw,choice,emission,Nat.add_sub_cancel,quantum,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem authentic (c p : CTS.Program) (w : Word) (n : Nat) :
    logs (capture c p w n) ∧ trace (seed c p w) (capture c p w n)=Observer.bit c p w n :=
  ⟨(inside ..).1,(both ..).trans (leak ..)⟩

theorem ordered (c p : CTS.Program) (w : Word) (h : n<m) (a b : Bool) :
    photo c p w n a<photo c p w m b := by
  have e := Nat.add_lt_add_left (deeper c w h) (threshold c p w)
  change level c p w n<level c p w m at e
  have u : begin (level c p w n+1) ≤ begin (level c p w m) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul e e)
  exact Nat.lt_trans (Nat.lt_of_lt_of_le (inside ..).2.2 u) (inside ..).2.1

theorem after (c p : CTS.Program) (w : Word) (n : Nat) (b : Bool) :
    headDate c p w n<photo c p w n b :=
  Nat.lt_trans (before ..) (inside ..).2.1

end Rule30.Penta.Path
