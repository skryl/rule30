import Rule30.TrackSpoolFiveThirdSlots

/-! On the plain board the third physical cursor reconstructs the
third phase and distinguishes eventual exhaustion on this language.
The same word and geometry give every pass through 2d+9. This is
a scheduled read of the final panel, separate from any detector. -/
namespace Rule30.TrackSpool.Five.Third
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def phase (x : Row) (s : Nat) (z : Int) (r m : Nat) :=
  probe x s (Second.post (Second.tail z r m) r) (r-1) 14
def read (x : Row) (z : Int) (s r n m : Nat) (y : Bool) : Window.Config :=
  let p := tap x s z r m false
  let q := tap x s z r m true
  let f := phase x s z r m
  ⟨Weave.slot f,tape x z s r n p q f y m⟩
def decode (x : Row) (z : Int) (r d e m i : Nat) :=
  if i<2*d+8 then Five.decode x z r d e m i
  else read x (Second.top z r) (Second.calendar d e i) r (Depth.maximum d) m (Cross.odd i)

variable {x : Row} {z : Int} {s r n d k e i : Nat} {bs : Word}

theorem finalBit (h : Live x s z .zero r bs) (ne : bs≠[]) (l : 0<r) :
    phase (run x s) s z r bs.length=(Count.zero.finish bs).clear := by
  have t := lastPanel (n:=0) h ne
  rw [Nat.zero_add] at t
  rw [Count.total,phase,point t (by omega) (by decide),(marks _).2.2.2];rfl

theorem signal (h : Live x s z .zero r bs) (ne : bs≠[]) (l : 0<r) (a : 0<d)
    (c : bs.count false≤4) :
    phase (run x s) s z r bs.length=false ↔ Halts CTS.next CTS.halted (Depth.source d bs) := by
  rw [finalBit h ne l,Count.total,Five.signal a ne c]

theorem source (l : 0<d) (g : Count.fits .zero bs) (y : Bool) :
    Code.epoch (Depth.source d bs) (2*d+8+y.toNat)=
      (⟨Weave.slot (Count.zero.finish bs).clear,
        Lanes.text (Count.zero.finish bs).clear y (line (Depth.maximum d) bs)⟩ : Window.Config) := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,epoch l g];rfl
  rw [Bool.toNat_true,Code.epoch,epoch l g,Weave.first];rfl

theorem exactRow (h : Live x s z .zero r bs) (ne : bs≠[]) (g : Count.fits .zero bs)
    (l : 0<d) (a : Depth.radius d≤r) (y : Bool) :
    read (run x s) z s r (Depth.maximum d) bs.length y=
      Code.epoch (Depth.source d bs) (2*d+8+y.toNat) := by
  have t := Nat.le_trans (budget d) a
  have p : 0<Depth.maximum d := Nat.two_pow_pos _
  simp only [read,cursor h ne (by omega),finalBit h ne (by omega),content h g p t,source l g]
  rfl

theorem all (z : Int) (ne : bs≠[]) (h : bs.count false≤4) (l : 0<d)
    (a : Depth.radius d≤r) (m : Second.span r*bs.length≤e) (u : i≤2*d+9) :
    decode (run (Second.load z r bs) (Second.calendar d e i)) z r d e bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  by_cases v : i<2*d+8
  · rw [decode,if_pos v]
    exact Five.all z ne h a m (by omega)
  have f : 2*d+8+(Cross.odd i).toNat=i := by
    unfold Cross.odd
    by_cases q : i%2=1 <;> simp [q] <;> omega
  have g : Count.fits .zero bs := by simpa [Count.fits,Count.val] using h
  rw [decode,if_neg v,Second.calendar,if_neg (by omega),exactRow
    (ordinary (show Second.span r*bs.length≤e+(i-(2*d+4)) by omega) z)
    ne g l a,f,Code.source]

end Rule30.TrackSpool.Five.Third
