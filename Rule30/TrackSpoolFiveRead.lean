import Rule30.TrackSpoolFiveSlots
import Rule30.TrackSpoolSecondRun

/-! On the plain board read the initial configuration and all
passes through X and Y of the second dependent turn. Any positive
number of useful sites, any depth, and up to four cold positions
in any order. The fifth-state cursor at offset eight is the true
second phase, including the return to phase four on three colds. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2200000

def tape (x : Row) (z : Int) (s r n : Nat) (which p q y : Bool) : Nat → Word
  | 0 => []
  | m+1 => fieldAt x z s r n which p q y ++
      tape x (Second.lower z r) s r n which p q y m
def read (x : Row) (z : Int) (s r n m : Nat) (which y : Bool) : Window.Config :=
  let p := tap x s z r m false
  let q := tap x s z r m which
  ⟨Weave.slot q,tape x z s r n which p q y m⟩
def decode (x : Row) (z : Int) (r d e m i : Nat) :=
  if i<2*d+4 then Second.firstRead x (Second.top z r) r d (i/2) m (Cross.odd i)
  else read x (Second.top z r) (Second.calendar d e i) r (Depth.maximum d) m
    (decide (2*d+6≤i)) (Cross.odd i)

variable {x : Row} {z : Int} {s r n d k e i : Nat} {u : Count} {bs : Word}

theorem content (h : Live x s z u r bs) (f : u.fits bs)
    (a : 0<n) (t : 960*n≤r) (which p q y : Bool) :
    tape (run x s) z s r n which p q y bs.length=Lanes.text q y
      (emit (if which then action n p else initial n) u bs) := by
  induction bs generalizing z u with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    obtain ⟨v,w⟩ := Count.parts f
    rw [List.length_cons,tape,written h v a t,ih (pass h).1 w,emit,Lanes.text_append]
    cases which <;> rfl

def config (n : Nat) (bs : Word) (which y : Bool) : Window.Config :=
  let u := Count.zero.finish bs
  let q := if which then u.second else u.p
  ⟨Weave.slot q,Lanes.text q y (emit (if which then action n u.p else initial n) .zero bs)⟩

theorem epoch (d : Nat) (f : Count.fits .zero bs) (v y : Bool) :
    Code.epoch (Depth.source d bs) (Second.which d v y)=config (Depth.maximum d) bs v y := by
  have c : Depth.scan (Depth.maximum d) true bs=
      ((Count.zero.finish bs).p,emit (initial (Depth.maximum d)) .zero bs) := scan _ .zero _
  cases v <;> cases y
  · rw [Second.which,show Second.extra false false=0 from rfl,Nat.add_zero,Depth.beyond,c];rfl
  · rw [Second.which,show Second.extra false true=1 from rfl,Code.epoch,Depth.beyond,c,
      Weave.first];rfl
  · rw [show Second.which d true false=2*d+6 by unfold Second.which Second.extra;simp,
      second d f];rfl
  rw [show Second.which d true true=2*d+6+1 by unfold Second.which Second.extra;simp,
    Code.epoch,second d f,Weave.first]
  rfl

theorem exactRow (h : Live x s z .zero r bs) (ne : bs≠[]) (f : Count.fits .zero bs)
    (t : 960*Depth.maximum d≤r) (which y : Bool) :
    read (run x s) z s r (Depth.maximum d) bs.length which y=
      Code.epoch (Depth.source d bs) (Second.which d which y) := by
  have a : 0<Depth.maximum d := Nat.two_pow_pos _
  simp only [read,cursor h ne (by omega),content h f a t,epoch d f]
  rfl

theorem all (z : Int) (ne : bs≠[]) (h : bs.count false≤4)
    (a : Depth.radius d≤r) (m : Second.span r*bs.length≤e) (u : i≤2*d+7) :
    decode (run (Second.load z r bs) (Second.calendar d e i)) z r d e bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  by_cases v : i<2*d+4
  · rw [decode,if_pos v,Second.calendar,if_pos v,Second.previous _ _ a (by omega),Code.source,
      show 2*(i/2)+(Cross.odd i).toNat=i by
        unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega]
  have f : Second.which d (decide (2*d+6≤i)) (Cross.odd i)=i := by
    unfold Second.which Second.extra Cross.odd
    by_cases q : i%2=1 <;> by_cases w : 2*d+6≤i <;> simp [q,w] <;> omega
  have g : Count.fits .zero bs := by simpa [Count.fits,Count.val] using h
  rw [decode,if_neg v,Second.calendar,if_neg v,exactRow
    (ordinary (show Second.span r*bs.length≤e+(i-(2*d+4)) by omega) z)
    ne g (show 960*Depth.maximum d≤r by unfold Depth.radius at a;omega),f,Code.source]

end Rule30.TrackSpool.Five
