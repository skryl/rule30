import Rule30.TrackSpoolCrossInstall

/-!
The same physical input supports all earlier passes and the new
cross-lane pass. All sampling dates increase strictly. The observer
has a depth, a prefix size, a lane count and a fixed list of addresses.
It never evaluates the carry or selects addresses by input values.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxHeartbeats 2600000

def earlyTape (x : Row) (d k : Nat) (y : Bool) (z : Int) (r : Nat) : Nat → Word
  | 0 => []
  | m+1 => Depth.tapeAt x (start z r) (Depth.live d k) (Depth.cold d k) y ++
      earlyTape x d k y (lower z r) r m

def early (x : Row) (d k : Nat) (y : Bool) (z : Int) (r m : Nat) : Config :=
  ⟨Weave.slot (x (z+5+↑(Depth.clock d k y))),earlyTape x d k y z r m⟩

def odd (i : Nat) := decide (i%2=1)
def calendar (d e i : Nat) := if i=2*d+4 then time e else Depth.clock d (i/2) (odd i)
def decode (y : Row) (z : Int) (r d e m i : Nat) : Config :=
  if i=2*d+4 then read y (time e) z r (Depth.maximum d) m
  else early y d (i/2) (odd i) z r m

variable {x : Row} {r d e k : Nat} {z : Int} {bs : Word}

theorem earlyContent (h : Fits x z r bs) (a : Depth.radius d≤r) (l : k≤d+1) (y : Bool) :
    earlyTape (run x (Depth.clock d k y)) d k y z r bs.length=
      Lanes.text true y (Depth.word d k bs) := by
  induction bs generalizing z with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    have p := congrArg CTS.Config.tape (Depth.projection (Depth.displayed (near h a) l y))
    change Depth.tapeAt (run x (Depth.clock d k y)) (start z r)
      (Depth.live d k) (Depth.cold d k) y=Lanes.text true y (Depth.piece d k b) at p
    rw [List.length_cons,earlyTape,p,ih (split _ h).2,
      Depth.word,Depth.word,List.flatMap_cons,Lanes.text_append]

theorem earlyCursor (h : Front.East x z) (d k : Nat) (y : Bool) :
    run x (Depth.clock d k y) (z+5+↑(Depth.clock d k y))=true := by
  have t : Depth.clock d k y%5=0 := Front.five _
  rw [Window.downstream h _ _ (by omega),Pulse.travel,Pulse.base]
  exact decide_eq_true (by omega)

theorem previous (h : Fits x z r bs) (u : Front.East x z)
    (a : Depth.radius d≤r) (l : k≤d+1) (y : Bool) :
    early (run x (Depth.clock d k y)) d k y z r bs.length=
    Code.epoch (Depth.source d bs) (2*k+y.toNat) := by
  rw [early,earlyCursor u,earlyContent h a l,Depth.tape _ _ l]

theorem ordered (a : Depth.radius d≤r) (l : r≤e) {i : Nat} (h : i<2*d+4) :
    calendar d e i<calendar d e (i+1) := by
  rw [calendar,if_neg (by omega),calendar]
  split
  · have g : Depth.clock d (i/2) (odd i)≤Depth.horizon d :=
      Depth.timeBound _ _ (by omega) _
    have b := later e
    have := Nat.lt_two_pow_self (n:=e)
    unfold Depth.radius at a
    omega
  rcases show i%2=0 ∨ i%2=1 by omega with b|b
  · rw [odd,odd,decide_eq_false (by omega),decide_eq_true (by omega),
      show (i+1)/2=i/2 by omega]
    exact (Depth.increasing d _).1
  rw [odd,odd,decide_eq_true b,decide_eq_false (by omega),show (i+1)/2=i/2+1 by omega]
  exact (Depth.increasing d _).2

def Record (x : Row) (z : Int) (r d e : Nat) (bs : Word) :=
  ∀i≤2*d+4,decode (run x (calendar d e i)) z r d e bs.length i=
    iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i)

theorem runAll (h : Fits x z r bs) (u : Front.East x z)
    (a : Depth.radius d≤r) (l : pitch r*bs.length≤e) : Record x z r d e bs := by
  intro i t
  rw [decode,calendar]
  by_cases v : i=2*d+4
  · rw [if_pos v,if_pos v,v]
    exact reached u h (by unfold Depth.radius at a;omega) l
  rw [if_neg v,if_neg v,previous h u a (by omega),Code.source,
    show 2*(i/2)+(odd i).toNat=i by unfold odd;by_cases q : i%2=1 <;> simp [q] <;> omega]

end Rule30.TrackSpool.Cross
