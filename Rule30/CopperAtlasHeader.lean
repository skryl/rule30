import Rule30.CopperAtlasInstall

/-! The exact installed row carries the literal table and a unique physical duration for each live queue transition, including arbitrary later payload steps. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
variable (p : Program) (w : Word)
variable (a b : Bool)

theorem legal : 0<header p w a b := by
  unfold header;have := strict p w a b;have := elevated p w;omega

theorem copyHeader (i : Int) (l : header p w a b≤i) :
    seed p w a b i=(q p w).base (i-header p w a b) := by
  let d := -header p w a b
  have u : Edge.Finite (q p w).base :=
    ⟨↑(rawSize p w),fun j h => (q p w).north j (Int.le_of_lt h)⟩
  rw [show i-header p w a b=d+i by unfold d;omega]
  change _=Copper.place (q p w).base d i
  refine Edge.previous (finite p w a b) (translated u d) (t:=book p w a b) ?_ i l
  intro j g
  have y : 0<height p w := elevated p w
  have r : origin p w a b+height p w≤j := g
  have v : 0≤d+j := by unfold d header;omega
  rw [old p w a b _ (by omega),top p w _ (by omega),shiftFrame,
    show j-origin p w a b-height p w=d+j by unfold d header;omega,
    book,time,stride,Nat.mul_assoc]
  exact ((q p w).clock.fixed _ _ v).symm

theorem stable : Returns (seed p w a b) (header p w a b) (period p w) := by
  let d := -header p w a b
  have z (i : Int) (h : header p w a b≤i) :
      seed p w a b i=Copper.place (q p w).base d i := by
    rw [copyHeader p w a b _ h,Copper.place,show d+i=i-header p w a b by unfold d;omega]
  intro i h
  rw [Ruler.same z _ _ h,z _ h,shiftFrame,Copper.place]
  exact (q p w).returns _ (by unfold d;omega)

def unit : Clock where
  x := seed p w a b
  d := header p w a b
  P := period p w
  E := age 0 (input p w a b)
  B j := Copper.locate (seed p w a b) (header p w a b) 0 (period p w*2^j)
  H := stable p w a b
  L j := Copper.found ((layout p w a b).source a b)
    (Int.le_of_lt (legal p w a b)) ((q p w).dyad j)

def sender : Clock where
  x := seed p w a b
  d := header p w a b
  P := stride p w
  E := age 0 (input p w a b)
  B := (unit p w a b).distance
  H i l := by
    have t := (stable p w a b).repeatAt 101 0 i l
    rwa [Nat.add_zero,Ruler.origin] at t
  L j := by
    rw [stride,Nat.mul_comm (period p w),Nat.mul_assoc]
    exact (Fuse.oddChange ((unit p w a b).change j) (by decide : 101%2=1)).1

theorem table : Queue.Binary.Loaded (sender p w a b) (program p) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change seed p w a b (header p w a b+↑i)=_
  rw [copyHeader p w a b _ (by omega),show header p w a b+↑i-header p w a b=↑i by omega,
    GuardFork.Socket.base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  change ((Queue.Fast.raw (program p))[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem advance (i : Nat) (l : live (program p) (input p w a b) (i+1)) :
    let c := sender p w a b
    let t := strobe p w a b i
    let s := current p w a b i
    Queue.Binary.State c s t ∧ parse c (rawSize p w) (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c (Queue.Fast.shape (program p)) (c.row t) d ↔ d=k) ∧
      t+k=strobe p w a b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) :=
  Queue.Binary.move (table p w a b) rfl l

theorem physical (k : Nat) (i : Int) :
    (sender p w a b).row (strobe p w a b k) i=
      run (seed p w a b) (time p w a b k) (i+↑(time p w a b k)) := rfl

end Rule30.Copper.Atlas
