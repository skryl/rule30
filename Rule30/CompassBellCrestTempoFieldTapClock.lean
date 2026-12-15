import Rule30.CompassBellCrestTempoFieldTapLoad

/-! The repaired board is itself a calibrated Queue clock. It
retains the original header and all taps down through the selected
one. Its western period supplies witnesses at every deeper level. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Fast (Clock)
open Ruler (frame)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field

def station (t : Nat) := Focus.station (t+24)
def input (t : Nat) := Key.tap (station t)+13
def pos (c : Clock) (n : Nat) := input (c.P*n)-↑(c.P*n:Nat)
def shift (c : Clock) (n j : Nat) := c.tap (j+1)-pos c n
def incoming (c : Clock) (n j : Nat) : Row := fun i => c.x (i+shift c n j)
def board (c : Clock) (n j : Nat) (e : Bool) :=
  load (incoming c n j) (c.P*n) (station (c.P*n)) (Key.polarity c j) e
def edge (c : Clock) (n j : Nat) := c.d-shift c n j

variable (c : Clock) (n j : Nat) (e : Bool)

theorem launchAt :
    Tap.Route (run (board c n j e) (c.P*n)) (station (c.P*n)) (Key.polarity c j) e :=
  routed ..

theorem opening : Key.Open (run (board c n j e) (c.P*n+24)) (station (c.P*n)) false :=
  opens ..

theorem base : Base (board c n j e) (Flare.site 0) 47 := by
  apply Key.exterior (opening c n j e)
  · unfold station Focus.station Key.address gate;omega
  unfold station Focus.station;omega

theorem moved (t : Nat) (i : Int) :
    run (incoming c n j) t i=run c.x t (i+shift c n j) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem retained (t : Nat) (i : Int) (l : pos c n+↑t≤i) :
    run (board c n j e) t i=run c.x t (i+shift c n j) := by
  rw [board,saved _ _ _ _ _ _ _ l,moved]

theorem kept (t : Nat) (i : Int) (l : pos c n≤i) :
    frame (board c n j e) t i=frame c.x t (i+shift c n j) := by
  rw [frame,frame,retained _ _ _ _ _ _ (by omega)]
  congr 1
  omega

theorem order : Flare.site 0≤pos c n ∧ pos c n≤edge c n j := by
  constructor
  · unfold pos input station Focus.station Key.tap Key.address gate Flare.site;omega
  unfold edge shift Clock.tap
  omega

def clock (k : Nat) (h : c.P=2^k) : Clock where
  x := board c n j e
  d := edge c n j
  P := c.P
  E := c.E
  H := by
    intro i hi
    have f := (order c n j).2
    rw [kept _ _ _ _ _ _ (by omega),c.H _ (by unfold edge at hi;omega)]
    exact (retained c n j e 0 i (by omega)).symm
  B u := (edge c n j-inspect (Flare.site 0) (2^(k+u))).toNat
  L u := by
    have s := interior (Flare.site 0) (2^(k+u))
    obtain ⟨a,b⟩ := order c n j
    rw [h,←Nat.pow_add,
      show edge c n j-↑(edge c n j-inspect (Flare.site 0) (2^(k+u))).toNat=
        inspect (Flare.site 0) (2^(k+u)) by omega]
    exact (base c n j e).changed _

variable {c : Clock} {k : Nat} (h : c.P=2^k)

theorem selected : (clock c n j e k h).tap (j+1)=pos c n := by
  let q := clock c n j e k h
  have a := c.change (j+1)
  have b := q.change (j+1)
  have same (v : Nat) (i : Int) (l : pos c n≤i) :
      q.row v i=c.row v (i+shift c n j) := kept c n j e (c.P*v) i l
  have raw (i : Int) (l : pos c n≤i) : q.x i=c.x (i+shift c n j) :=
    retained c n j e 0 i (by omega)
  rcases Int.lt_trichotomy (q.tap (j+1)) (pos c n) with lo|eq|hi
  · have f := b.2 _ lo
    rw [same _ _ (by omega),raw _ (by omega),show pos c n+shift c n j=c.tap (j+1)
      by unfold shift;omega] at f
    exact False.elim (a.1 f)
  · exact eq
  apply False.elim
  apply b.1
  rw [same _ _ (by omega),raw _ (by omega)]
  exact a.2 _ (by unfold shift;omega)

theorem calibrated : Key.polarity (clock c n j e k h) j=Key.polarity c j := by
  rw [Key.polarity,Key.polarity,selected n j e h]
  have f := kept c n j e (c.P*Key.reference c j) (pos c n) (Int.le_refl _)
  rw [show pos c n+shift c n j=c.tap (j+1) by unfold shift;omega] at f
  exact congrArg Bool.not f

theorem loaded {p : CTS.Program} (g : c.Loaded p) :
    (clock c n j e k h).Loaded p := by
  apply Eq.trans _ g
  unfold Clock.table
  congr 1
  funext i
  change frame (board c n j e) (c.P-1) (edge c n j+1+↑i.val)=_
  have s := (order c n j).2
  rw [kept _ _ _ _ _ _ (by omega)]
  congr 1
  unfold edge
  omega

theorem value : run (board c n j e) (c.P*n) (input (c.P*n))=c.row n (c.tap (j+1)) := by
  rw [retained _ _ _ _ _ _ (by unfold pos;omega),Clock.row,frame]
  rw [show input (c.P*n)+shift c n j=c.tap (j+1)+↑(c.P*n:Nat) by unfold shift pos;omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
