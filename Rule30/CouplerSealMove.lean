import Rule30.CouplerSealRead

/-! The tagged orbit executes the original table with one fixed
omitted position. The probe width is independent of the input.
At any live step only the row and the fixed shape supply the wait. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Queue (cost production crossed body limit skip)
open Queue.Fast (shape fetchRaw fetched)
open Queue.Flare.Focus (agedLoaded)
open Queue.Flare.Focus.Path (state elapsed successor reaches)
open Current (reader)

def sample (c : Clock) (s : List Nat) (x : Row) :=
  extract s.sum (c.table (s.sum+1) x)

theorem byLength (c : Clock) (x : Row) (m n : Nat) (h : m≤n) :
    c.table m x=(c.table n x).take m := by
  apply List.ext_getElem
  · simp [Clock.table,Nat.min_eq_left h]
  intro i l r
  simp only [Clock.table,List.getElem_take,List.getElem_ofFn]

private theorem truncate (w : Word) (k : Nat) :
    extract k (w.take (k+1))=extract k w := by
  rw [extract,extract,List.take_take,Nat.min_eq_left (by omega),List.drop_take]
  rw [List.take_take,Nat.min_eq_left (by omega)]

variable (P u : Word)

theorem reads (n : Nat) :
    let c := reader (label P u) u
    sample c (shape (prog P)) (c.row n)=raw (prog P) := by
  have e (Q : Word) : (shape (prog Q)).sum=8*Q.length+56 := Track.Shape.total Q
  have h : (shape (prog P)).sum+1≤(shape (prog (label P u))).sum := by
    rw [e,e,label,List.length_append,List.length_cons]
    omega
  dsimp only
  rw [sample,byLength _ _ _ _ h,truncate]
  exact literal P u n

def wait (c : Clock) (s : List Nat) (x : Row) (j : Nat) (b : Bool) (w : Word) :=
  skip j b+2^(limit (j+3) w)*body (if b then fetchRaw s (sample c s x) j else [])

def Move (c : Clock) (s : List Nat) (x : Row) (t : Nat) :=
  ∃j b w,c.parse x j (b::w)=true ∧ t=wait c s x j b w

theorem duration (n j : Nat) (b : Bool) (w : Word) :
    let c := reader (label P u) u
    wait c (shape (prog P)) (c.row n) j b w=cost (prog P) j b w := by
  dsimp only
  have q := reads P u n
  dsimp only at q
  rw [wait,q,fetched]
  rfl

theorem move {n j : Nat} {b : Bool} {w : Word}
    (e : (reader (label P u) u).E+n=launch j (b::w)) (t : Nat) :
    let c := reader (label P u) u
    Move c (shape (prog P)) (c.row n) t ↔ t=cost (prog P) j b w := by
  let c := reader (label P u) u
  constructor
  · rintro ⟨k,a,v,z,rfl⟩
    obtain ⟨rfl,g⟩ := (c.parsed e _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact duration P u ..
  rintro rfl
  exact ⟨j,b,w,(c.parsed e ..).mpr ⟨rfl,rfl⟩,(duration P u n j b w).symm⟩

theorem view (n : Nat) (i : Int) :
    let c := reader (label P u) u
    frame ((code P).row u) (c.P*n) (i+offset (label P u) u)=c.row n i := by
  rw [installed,←Current.installed]
  exact Current.view _ _ n i

end Rule30.Coupler.Seal
