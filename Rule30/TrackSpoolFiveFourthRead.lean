import Rule30.TrackSpoolFiveFourthSlots

/-! The fourth X and Y use the same clear signal as the third.
This gives full phase and tape on every pass through 2d+11, with
no additional spacing assumption. -/
namespace Rule30.TrackSpool.Five.Fourth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def read (x : Row) (z : Int) (s r n m : Nat) (y : Bool) : Window.Config :=
  let p := tap x s z r m false
  let q := tap x s z r m true
  let f := Third.phase x s z r m
  ⟨Weave.slot f,tape x z s r n p q f y m⟩
def decode (x : Row) (z : Int) (r d e m i : Nat) :=
  if i<2*d+10 then Third.decode x z r d e m i
  else read x (Second.top z r) (Second.calendar d e i) r (Depth.maximum d) m (Cross.odd i)

variable {x : Row} {z : Int} {s r n d k e i : Nat} {bs : Word}

theorem source (l : 0<d) (g : Count.fits .zero bs) (y : Bool) :
    Code.epoch (Depth.source d bs) (2*d+10+y.toNat)=
      (⟨Weave.slot (Count.zero.finish bs).clear,
        Lanes.text (Count.zero.finish bs).clear y (line (Depth.maximum d) bs)⟩ : Window.Config) := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,epoch l g];rfl
  rw [Bool.toNat_true,Code.epoch,epoch l g,Weave.first];rfl

theorem exactRow (h : Live x s z .zero r bs) (ne : bs≠[]) (g : Count.fits .zero bs)
    (l : 0<d) (a : Depth.radius d≤r) (y : Bool) :
    read (run x s) z s r (Depth.maximum d) bs.length y=
      Code.epoch (Depth.source d bs) (2*d+10+y.toNat) := by
  have t := Nat.le_trans (budget d) a
  have p : 0<Depth.maximum d := Nat.two_pow_pos _
  simp only [read,cursor h ne (by omega),Third.finalBit h ne (by omega),content h g p t,source l g]
  rfl

theorem all (z : Int) (ne : bs≠[]) (h : bs.count false≤4) (l : 0<d)
    (a : Depth.radius d≤r) (m : Second.span r*bs.length≤e) (u : i≤2*d+11) :
    decode (run (Second.load z r bs) (Second.calendar d e i)) z r d e bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  by_cases v : i<2*d+10
  · rw [decode,if_pos v]
    exact Third.all z ne h l a m (by omega)
  have f : 2*d+10+(Cross.odd i).toNat=i := by
    unfold Cross.odd
    by_cases q : i%2=1 <;> simp [q] <;> omega
  have g : Count.fits .zero bs := by simpa [Count.fits,Count.val] using h
  rw [decode,if_neg v,Second.calendar,if_neg (by omega),exactRow
    (ordinary (show Second.span r*bs.length≤e+(i-(2*d+4)) by omega) z)
    ne g l a,f,Code.source]

end Rule30.TrackSpool.Five.Fourth
