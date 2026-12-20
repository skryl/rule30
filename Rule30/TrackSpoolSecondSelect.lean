import Rule30.TrackSpoolSecondWindow

/-! One additional two-way selection by the external observer per
lane. The raw incoming all-live bit selects the stock panel to
sample for a middle group. This removes the depth bound for any
two cold positions, including adjacent ones, without an input cut.
All exact output letters and padding are still sampled cells. -/
namespace Rule30.TrackSpool.Second.Select
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def chooser (x : Row) (z : Int) (s : Nat) : Reach :=
  if x (z-8+↑s) then .before else .after
def tape (x : Row) (z : Int) (s r n : Nat) (second p q y : Bool) : Nat → Word
  | 0 => []
  | m+1 => sectionWith (chooser x z s) x z s r n second p q y ++
      tape x (lower z r) s r n second p q y m
def read (x : Row) (z : Int) (s r n m : Nat) (second y : Bool) : TrackSpool.Window.Config :=
  let p := x (tap z r m false+s)
  let q := x (tap z r m second+s)
  ⟨Weave.slot q,tape x z s r n second p q y m⟩
def decode (x : Row) (z : Int) (r d e m i : Nat) :=
  if i<2*d+4 then firstRead x (top z r) r d (i/2) m (Cross.odd i)
  else read x (top z r) (calendar d e i) r (Depth.maximum d) m (decide (2*d+6≤i)) (Cross.odd i)

variable {x : Row} {z : Int} {s r n d k e i : Nat} {b : Bool} {u : Count} {bs : Word}

theorem works (h : Live x s z u r (b::bs)) (a : 0<r) (n : Nat) :
    (chooser (run x s) z s).Works n u b := by
  have g := stripe (parts h).1 a (show 8<20 by decide)
  rw [(persistent _).2.2.2.1,Cross.raw] at g
  have p : run x s (z-8+↑s)=u.clear := (Option.some.inj g).symm
  rw [chooser,p]
  cases u <;> simp [Count.clear,Reach.Works]

theorem content (h : Live x s z u r bs)
    (a : 0<n) (t : 768*n≤r) (second p q y : Bool) :
    tape (run x s) z s r n second p q y bs.length=Lanes.text q y
      (if second then flush n p u bs else (Depth.scan n u.p bs).2) := by
  induction bs generalizing z u with
  | nil => cases second <;> cases y <;> rfl
  | cons b bs ih =>
    have w := (Count.parts h.1).1
    rw [List.length_cons,tape,readWith h a (works h (by omega) _) t,ih (pass h).1]
    cases second
    · simp only [Bool.false_eq_true,↓reduceIte,Depth.scan,Count.toggle w,Lanes.text_append]
    simp only [↓reduceIte,flush,Lanes.text_append]

theorem exactRow (h : Live x s z .none r bs) (ne : bs≠[])
    (t : 768*Depth.maximum d≤r) (second y : Bool) :
    read (run x s) z s r (Depth.maximum d) bs.length second y=
      Code.epoch (Depth.source d bs) (which d second y) := by
  have a : 0<Depth.maximum d := Nat.two_pow_pos _
  have p (v : Bool) : run x s (tap z r bs.length v+s)=cursor (Count.finish .none bs) v :=
    last h ne (by omega) v
  simp only [read,p,content h a t,epoch d h.1]
  rfl

theorem all (z : Int) (ne : bs≠[]) (h : Count.fits .none bs)
    (a : Depth.radius d≤r) (m : span r*bs.length≤e) (u : i≤2*d+7) :
    decode (run (load z r bs) (calendar d e i)) z r d e bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  by_cases v : i<2*d+4
  · rw [decode,if_pos v,calendar,if_pos v,previous _ _ a (by omega),Code.source,
      show 2*(i/2)+(Cross.odd i).toNat=i by
        unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega]
  have f : which d (decide (2*d+6≤i)) (Cross.odd i)=i := by
    unfold which extra Cross.odd
    by_cases q : i%2=1 <;> by_cases w : 2*d+6≤i <;> simp [q,w] <;> omega
  rw [decode,if_neg v,calendar,if_neg v,exactRow
    (ordinary h (show span r*bs.length≤e+(i-(2*d+4)) by omega) z)
    ne (show 768*Depth.maximum d≤r by unfold Depth.radius at a;omega),f,Code.source]

end Rule30.TrackSpool.Second.Select
