import Rule30.TrackSpoolSecondRead

/-! A unified schedule through the second dependent turn. The two
extra turns follow all independent passes on one unmodified row.
Every input site, time and lane is fixed before the data are known.
After the first crossing the two physical phase bits choose scripts. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2200000

def firstTape (x : Row) (z : Int) (r d k : Nat) (y : Bool) : Nat → Word
  | 0 => []
  | m+1 => Depth.tapeAt x (origin z r) (Depth.live d k) (Depth.cold d k) y ++
      firstTape x (lower z r) r d k y m
def firstRead (x : Row) (z : Int) (r d k m : Nat) (y : Bool) : Window.Config :=
  ⟨Weave.slot (x (z+5+↑(Depth.clock d k y))),firstTape x z r d k y m⟩
def calendar (d e i : Nat) :=
  if i<2*d+4 then Depth.clock d (i/2) (Cross.odd i) else time (e+(i-(2*d+4)))
def decode (x : Row) (z : Int) (r d e m i : Nat) :=
  if i<2*d+4 then firstRead x (top z r) r d (i/2) m (Cross.odd i)
  else read x (top z r) (calendar d e i) r (Depth.maximum d) m (decide (2*d+6≤i)) (Cross.odd i)

variable {x : Row} {z : Int} {s r n d k e i : Nat} {b : Bool} {bs : Word}

theorem near (h : Fits x z r (b::bs)) (l : Depth.radius d≤r) :
    Depth.near x d (origin z r) b := by
  intro i p q
  have v := (split 0 h).1
  have f := first (origin z r) r b []
  rw [show top (origin z r) r=z by unfold top origin;omega] at f
  have a : (z-i).toNat<span r := by unfold span origin width at *;omega
  have u : z-↑((z-i).toNat)=i := by unfold origin width at q;omega
  have m := Cross.look x 0 z (span r) _ a
  rw [v,←f,Cross.look _ _ _ _ _ a,Cross.raw,Cross.raw,u,run,run,Int.natCast_zero,Int.add_zero,
    load,Clear.head _ _ _ _ _ (by omega)] at m
  exact (Option.some.inj m).symm

theorem earlier (h : Fits x z r bs) (a : Depth.radius d≤r) (l : k≤d+1) (y : Bool) :
    firstTape (run x (Depth.clock d k y)) z r d k y bs.length=Lanes.text true y (Depth.word d k bs) := by
  induction bs generalizing z with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    have p := congrArg CTS.Config.tape (Depth.projection (Depth.displayed (near h a) l y))
    change Depth.tapeAt (run x (Depth.clock d k y)) (origin z r)
      (Depth.live d k) (Depth.cold d k) y=Lanes.text true y (Depth.piece d k b) at p
    rw [List.length_cons,firstTape,p,ih (split _ h).2,Depth.word,Depth.word,List.flatMap_cons,
      Lanes.text_append]

theorem previous (z : Int) (bs : Word) (a : Depth.radius d≤r) (l : k≤d+1) (y : Bool) :
    firstRead (run (load z r bs) (Depth.clock d k y)) (top z r) r d k bs.length y=
      Code.epoch (Depth.source d bs) (2*k+y.toNat) := by
  rw [firstRead,Cross.earlyCursor (east _ _ _),earlier (fits _ _ _) a l,Depth.tape _ _ l]

theorem increasingTime (a : Depth.radius d≤r) (m : r≤e) (i : Nat) :
    calendar d e i<calendar d e (i+1) := by
  rw [calendar,calendar]
  by_cases l : i<2*d+4
  · rw [if_pos l]
    split
    · rename_i h
      have u := Cross.ordered a m l
      rw [Cross.calendar,Cross.calendar,if_neg (by omega),if_neg (by omega)] at u
      exact u
    have g : Depth.clock d (i/2) (Cross.odd i)≤Depth.horizon d :=
      Depth.timeBound _ _ (by omega) _
    have b := future (e+(i+1-(2*d+4)))
    have p := Nat.lt_two_pow_self (n:=e+(i+1-(2*d+4)))
    unfold Depth.radius at a
    omega
  rw [if_neg l,if_neg (by omega)]
  let j := e+(i-(2*d+4))
  rw [show e+(i+1-(2*d+4))=j+1 by unfold j;omega]
  change time j<time (j+1)
  unfold time
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos j
  omega

theorem all (z : Int) (ne : bs≠[]) (h : Count.fits .none bs) (l : d≤1)
    (a : Depth.radius d≤r) (m : span r*bs.length≤e) (u : i≤2*d+7) :
    decode (run (load z r bs) (calendar d e i)) z r d e bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  by_cases v : i<2*d+4
  · rw [decode,if_pos v,calendar,if_pos v,previous _ _ a (by omega),Code.source,
      show 2*(i/2)+(Cross.odd i).toNat=i by
        unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega]
  let b := decide (2*d+6≤i)
  have f : extra b (Cross.odd i)=i-(2*d+4) := by
    unfold b extra Cross.odd
    by_cases q : i%2=1 <;> by_cases w : 2*d+6≤i <;> simp [q,w] <;> omega
  have g := four z ne h l (show 768*Depth.maximum d≤r by unfold Depth.radius at a;omega)
    m b (Cross.odd i)
  dsimp only at g
  rw [date,which,f,show 2*d+4+(i-(2*d+4))=i by omega] at g
  rw [decode,if_neg v,calendar,if_neg v]
  exact g

end Rule30.TrackSpool.Second
