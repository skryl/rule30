import Rule30.TrackSpoolLineTape

/-! One pair of ordinary rows works for every d and every pass. The
observer is supplied with d. Its bank sizes, moving positions and times
are independent of b, including at and after exhaustion. -/
namespace Rule30.TrackSpool.Line
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1000000

def index (d k : Nat) (y : Bool) := Depth.boundary (scale d k) y
def clock (d k : Nat) (y : Bool) := Front.stamp (index d k y)
def low (n : Nat) (y : Bool) := if y then 13*n else 9*n
def cursor (n : Nat) (y : Bool) := if y then 14*n+1 else 9*n
def point (z : Int) (d k : Nat) (y : Bool) :=
  if fixed d k then Depth.phaseAt z (scale d k) y
  else Front.site z (index d k y) (cursor (scale d k) y)
def anchor (z : Int) (n : Nat) (y : Bool) :=
  Front.base z (Depth.boundary n y)+1000*n+10-Window.phase y
def read (x : Row) (z : Int) (d k : Nat) (y : Bool) : Window.Config :=
  ⟨Weave.slot (x (point z d k y)),
    Depth.tapeAt x z (scale d k) (reserve d k) y ++
      Window.tail x (anchor z (scale d k) y) y (stock d k)⟩

structure Field (x : Row) (z : Int) (n : Nat) (y b : Bool) : Prop where
  east : Front.East x (Front.base z (Depth.boundary n y))
  copy : ∀ i,low n y≤i → i≤Depth.boundary n y →
    x (Front.site z (Depth.boundary n y) i)=b ∧
    x (Front.site z (Depth.boundary n y) i+3)=(!b)

variable {x : Row} {z : Int} {d k n m i r : Nat} {y b : Bool}

theorem cursorBounds (h : 0<n) :
    low n y≤cursor n y ∧ cursor n y≤Depth.boundary n y := by
  cases y <;> simp only [low,cursor,Depth.boundary,Bool.false_eq_true,↓reduceIte] <;> omega

theorem cursorFree (h : 0<n) (l : i<n) :
    cursor n y≠Depth.rank n y i r := by
  cases y <;> simp only [cursor,Depth.rank,Bool.false_eq_true,↓reduceIte] <;> split <;> omega

theorem suffixFree (a : m≤2*n) (l : i<n+m) (s : r<48) :
    Depth.zero z n y i r<anchor z n y+299 := by
  unfold Depth.zero anchor Window.phase
  split <;> omega

theorem display (h : Field x z n y b) (a : m≤2*n) : Depth.Shows x z n m y b := by
  constructor
  · rw [Depth.phaseAt,h.east _ (by omega),Pulse.base,decide_eq_true (by omega)]
  · intro i _ k _
    rw [Depth.zero,h.east _ (by omega),Pulse.base,decide_eq_false];omega
  · intro i l r s
    have q : low n y≤Depth.rank n y i r := by
      cases y <;> simp only [low,Depth.rank,Bool.false_eq_true,↓reduceIte] <;> split <;> omega
    exact (h.copy _ q (Depth.brightFits l s)).1
  intro i l
  have q : low n y≤Depth.inverse n y i := by
    cases y <;> simp only [low,Depth.inverse,Bool.false_eq_true,↓reduceIte]
    · omega
    split <;> omega
  exact (h.copy _ q (Depth.darkFits (by omega))).2

theorem background (h : Field x z n y b) : Window.Stock x (anchor z n y) y := by
  intro i l
  have u : Window.phase y≤4 := by unfold Window.phase;split <;> omega
  rw [anchor,h.east _ (by omega),Pulse.base,Window.value]
  apply decide_eq_decide.mpr
  omega

theorem picture (h : Field x z (scale d k) y b) :
    read x z d k y=Code.epoch (source d b) (2*k+y.toNat) := by
  have s := sizes d k
  have a := display h s.2.1
  have g := congrArg CTS.Config.tape (Depth.projection a)
  have p : x (point z d k y)=phase d k b := by
    rw [point,phase]
    split
    · exact a.phase
    have u := cursorBounds (y:=y) s.1
    exact (h.copy _ u.1 u.2).1
  have e : many (block y) (stock d k)=Lanes.text true y (letters (stock d k)) := by
    have t := Depth.tiles (stock d k) y true
    cases y <;> exact t
  simp only [Depth.projected] at g
  rw [read,p,g,Window.stockTail (background h),e,tape,data,Lanes.text_append]

theorem field (z : Int) (n : Nat) (b y : Bool) :
    Field (Front.row z b (Depth.boundary n y)) z n y b :=
  ⟨Front.east _ _ _,fun _ _ l => Front.copies _ _ l⟩

theorem orbit (z : Int) (b : Bool) (d k : Nat) (y : Bool) :
    read (run (Front.initial z b) (clock d k y)) z d k y=
      iterateSource CTS.next (source d b) (Code.elapsed (source d b) (2*k+y.toNat)) := by
  rw [Code.source]
  exact picture (field _ _ _ _)

theorem everyPass (z : Int) (b : Bool) (d e : Nat) :
    let k := e/2
    let y := decide (e%2=1)
    read (run (Front.initial z b) (clock d k y)) z d k y=
      iterateSource CTS.next (source d b) (Code.elapsed (source d b) e) := by
  dsimp only
  rw [orbit]
  have u : 2*(e/2)+(decide (e%2=1)).toNat=e := by
    by_cases p : e%2=1
    · rw [decide_eq_true p,Bool.toNat_true];omega
    rw [decide_eq_false p,Bool.toNat_false];omega
  rw [u]

end Rule30.TrackSpool.Line
