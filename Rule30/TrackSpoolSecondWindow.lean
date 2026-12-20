import Rule30.TrackSpoolSecondRun

/-! Unbounded depth with a fixed cut between the two possible cold
letters. The cut only selects the side of each lane on which to read
the one-cold state. Both sides have arbitrarily many stock panels. -/
namespace Rule30.TrackSpool.Second.Window
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def Ordered (bs : Word) (cut : Nat) :=
  (bs.take cut).count false≤1 ∧ ((bs.take cut).count false=0 → bs.count false=0)
def Order (u : Count) (bs : Word) (cut : Nat) :=
  (0<cut → u.val+(bs.take cut).count false≤1) ∧
    (u.val+(bs.take cut).count false=0 → bs.count false=0)
def side (cut : Nat) : Reach := if cut=0 then .after else .before

variable {x : Row} {z : Int} {s r n d k e i cut : Nat} {b : Bool} {u : Count} {bs : Word}

theorem begin (g : Ordered bs cut) : Order .none bs cut := by
  simpa [Order,Count.val] using (show (0<cut → (bs.take cut).count false≤1) ∧
    ((bs.take cut).count false=0 → bs.count false=0) from ⟨fun _ => g.1,g.2⟩)

theorem proceed (g : Order u (b::bs) cut) (n : Nat) :
    (side cut).Works n u b ∧ Order (u.step b) bs (cut-1) := by
  cases cut
  · cases u <;> cases b <;> simp [side,Reach.Works,Order,Count.val,Count.step] at * <;> omega
  rename_i c
  have t := g.1 (by omega)
  have q := g.2
  cases u <;> cases b <;>
    simp [side,Reach.Works,Order,Count.val,Count.step] at t q ⊢ <;> omega

def tape (x : Row) (z : Int) (s r n : Nat) (second p q y : Bool) : Nat → Nat → Word
  | _,0 => []
  | c,m+1 => sectionWith (side c) x z s r n second p q y ++
      tape x (lower z r) s r n second p q y (c-1) m
def read (x : Row) (z : Int) (s r n m cut : Nat) (second y : Bool) : TrackSpool.Window.Config :=
  let p := x (tap z r m false+s)
  let q := x (tap z r m second+s)
  ⟨Weave.slot q,tape x z s r n second p q y cut m⟩
def decode (x : Row) (z : Int) (r d e m cut i : Nat) :=
  if i<2*d+4 then firstRead x (top z r) r d (i/2) m (Cross.odd i)
  else read x (top z r) (calendar d e i) r (Depth.maximum d) m cut (decide (2*d+6≤i)) (Cross.odd i)

theorem content (h : Live x s z u r bs) (g : Order u bs cut)
    (a : 0<n) (t : 768*n≤r) (second p q y : Bool) :
    tape (run x s) z s r n second p q y cut bs.length=Lanes.text q y
      (if second then flush n p u bs else (Depth.scan n u.p bs).2) := by
  induction bs generalizing z u cut with
  | nil => cases second <;> cases y <;> rfl
  | cons b bs ih =>
    have w := (Count.parts h.1).1
    have f := proceed g n
    rw [List.length_cons,tape,readWith h a f.1 t,ih (pass h).1 f.2]
    cases second
    · simp only [Bool.false_eq_true,↓reduceIte,Depth.scan,Count.toggle w,Lanes.text_append]
    simp only [↓reduceIte,flush,Lanes.text_append]

theorem exactRow (h : Live x s z .none r bs) (ne : bs≠[]) (g : Ordered bs cut)
    (t : 768*Depth.maximum d≤r) (second y : Bool) :
    read (run x s) z s r (Depth.maximum d) bs.length cut second y=
      Code.epoch (Depth.source d bs) (which d second y) := by
  have a : 0<Depth.maximum d := Nat.two_pow_pos _
  have p (v : Bool) : run x s (tap z r bs.length v+s)=cursor (Count.finish .none bs) v :=
    last h ne (by omega) v
  simp only [read,p,content h (begin g) a t,epoch d h.1]
  rfl

theorem lateRows (z : Int) (ne : bs≠[]) (h : Count.fits .none bs) (g : Ordered bs cut)
    (a : Depth.radius d≤r) (m : span r*bs.length≤e) (l : 2*d+4≤i) (v : i≤2*d+7) :
    read (run (load z r bs) (calendar d e i)) (top z r) (calendar d e i) r
      (Depth.maximum d) bs.length cut (decide (2*d+6≤i)) (Cross.odd i)=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  have f : which d (decide (2*d+6≤i)) (Cross.odd i)=i := by
    unfold which extra Cross.odd
    by_cases q : i%2=1 <;> by_cases w : 2*d+6≤i <;> simp [q,w] <;> omega
  rw [calendar,if_neg (by omega),exactRow
    (ordinary h (show span r*bs.length≤e+(i-(2*d+4)) by omega) z)
    ne g (show 768*Depth.maximum d≤r by unfold Depth.radius at a;omega),f,Code.source]

theorem all (z : Int) (ne : bs≠[]) (h : Count.fits .none bs) (g : Ordered bs cut)
    (a : Depth.radius d≤r) (m : span r*bs.length≤e) (u : i≤2*d+7) :
    decode (run (load z r bs) (calendar d e i)) z r d e bs.length cut i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  by_cases v : i<2*d+4
  · rw [decode,if_pos v,calendar,if_pos v,previous _ _ a (by omega),Code.source,
      show 2*(i/2)+(Cross.odd i).toNat=i by
        unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega]
  rw [decode,if_neg v]
  exact lateRows _ ne h g a m (by omega) u

end Rule30.TrackSpool.Second.Window
