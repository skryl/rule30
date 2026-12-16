import Rule30.CopperTrackStage

/-! A finite inverse fit with fixed exteriors preserves the earlier chosen bit array. The literal execution table is present from startup. -/
namespace Rule30.Copper.Track.Fixture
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
open Atlas (shiftFlip depth bank rate rank prior advanceBank shiftFrame)
variable (z₀ : Fixture)
def target := advanceBank (stage z₀) (lag z₀)
def links := tick z₀ + 2*(stage z₀).period + 1

def layout : Dart.Socket where
  c := target z₀
  bound := height z₀+↑(rawSize z₀)
  stop i h := by
    change frame (stage z₀).x (period z₀*_) i=false
    rw [clear z₀ _ _ (by omega)]
    exact (q z₀).north _ (show ↑(rawSize z₀)≤i-height z₀ by omega)
  pos := by have := elevated z₀;omega
  time := tick z₀
  links := links z₀
  safe := by
    change tick z₀ + 2*(stage z₀).period<links z₀
    unfold links;omega

def seed := (layout z₀).seed z₀.a z₀.b
def date := (layout z₀).alarm z₀.a
def origin := (layout z₀).upper z₀.a-↑(tick z₀)
def header := origin z₀+height z₀

theorem finite : Edge.Finite (seed z₀) :=
  ⟨_,(layout z₀).support z₀.a z₀.b⟩

theorem strict : 0<origin z₀ := by
  let s := layout z₀
  have h : tick z₀+2*s.c.period<s.links := s.safe
  have z : 0<Dart.east (s.g z₀.a) := by unfold Dart.east;split <;> decide
  change 0<s.upper z₀.a-↑(tick z₀)
  unfold Dart.Socket.upper Dart.Socket.base Dart.port;omega

theorem limited : Edge.Finite (stage z₀).x := by
  refine ⟨height z₀+↑(rawSize z₀),?_⟩
  intro i l
  rw [top z₀ _ (by omega)]
  exact (q z₀).north _ (show ↑(rawSize z₀)≤i-height z₀ by omega)

theorem old (i : Int) (l : origin z₀<i) :
    frame (seed z₀) (book z₀) i=(stage z₀).x (i-origin z₀) := by
  let d := -origin z₀
  have u := Atlas.translated (limited z₀) d
  rw [show i-origin z₀=d+i by unfold d;omega]
  change _=Copper.place (stage z₀).x d i
  refine Edge.previous ((finite z₀).frame _) u
    (a:=origin z₀+1) (t:=lag z₀) ?_ i (by omega)
  intro j g
  let s := layout z₀
  have e : s.base z₀.a+(j+↑(tick z₀))=d+j := by
    unfold d origin Dart.Socket.upper;change s.base z₀.a+_= -(0-s.base z₀.a-_) + _;omega
  have n : 0<d+j := by unfold d;omega
  rw [←Ruler.add,ordered,shiftFrame,frame]
  change run (s.seed z₀.a z₀.b) s.time (j+↑(tick z₀))=_
  rw [s.installed,Dart.Socket.board,Copper.place,e,Dart.same _ _ _ _ (by omega),
    Dart.lane,if_pos n]
  rfl



theorem visible : 0<header z₀ := by
  unfold header;have := strict z₀;have := elevated z₀;omega

theorem copyHeader (i : Int) (l : header z₀≤i) :
    seed z₀ i=(q z₀).base (i-header z₀) := by
  let d := -header z₀
  have u : Edge.Finite (q z₀).base :=
    ⟨↑(rawSize z₀),fun j h => (q z₀).north j (Int.le_of_lt h)⟩
  rw [show i-header z₀=d+i by unfold d;omega]
  change _=Copper.place (q z₀).base d i
  refine Edge.previous (finite z₀) (Atlas.translated u d) (t:=book z₀) ?_ i l
  intro j g
  have y : 0<height z₀ := elevated z₀
  have r : origin z₀+height z₀≤j := g
  have v : 0≤d+j := by unfold d header;omega
  rw [old z₀ _ (by omega),top z₀ _ (by omega),shiftFrame,
    show j-origin z₀-height z₀=d+j by unfold d header;omega,
    book,time,stride,Nat.mul_assoc]
  exact ((q z₀).clock.fixed _ _ v).symm

theorem stable : Returns (seed z₀) (header z₀) (period z₀) := by
  let d := -header z₀
  have z (i : Int) (h : header z₀≤i) :
      seed z₀ i=Copper.place (q z₀).base d i := by
    rw [copyHeader z₀ _ h,Copper.place,show d+i=i-header z₀ by unfold d;omega]
  intro i h
  rw [Ruler.same z _ _ h,z _ h,shiftFrame,Copper.place]
  exact (q z₀).returns _ (by unfold d;omega)

def unit : Clock where
  x := seed z₀
  d := header z₀
  P := period z₀
  E := age 0 (z₀.input)
  B j := Copper.locate (seed z₀) (header z₀) 0 (period z₀*2^j)
  H := stable z₀
  L j := Copper.found ((layout z₀).source z₀.a z₀.b)
    (Int.le_of_lt (visible z₀)) ((q z₀).dyad j)

def sender : Clock where
  x := seed z₀
  d := header z₀
  P := stride z₀
  E := age 0 (z₀.input)
  B := (unit z₀).distance
  H i l := by
    have t := (stable z₀).repeatAt 101 0 i l
    rwa [Nat.add_zero,Ruler.origin] at t
  L j := by
    rw [stride,Nat.mul_comm (period z₀),Nat.mul_assoc]
    exact (Fuse.oddChange ((unit z₀).change j) (by decide : 101%2=1)).1

theorem table : Queue.Binary.Loaded (sender z₀) (z₀.prog) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change seed z₀ (header z₀+↑i)=_
  rw [copyHeader z₀ _ (by omega),show header z₀+↑i-header z₀=↑i by omega,
    GuardFork.Socket.base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  change ((Queue.Fast.raw (z₀.prog))[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem advance (i : Nat) (l : live (z₀.prog) (z₀.input) (i+1)) :
    let c := sender z₀
    let t := strobe z₀ i
    let s := state z₀.prog z₀.input i
    Queue.Binary.State c s t ∧ parse c (rawSize z₀) (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c (Queue.Fast.shape (z₀.prog)) (c.row t) d ↔ d=k) ∧
      t+k=strobe z₀ (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) :=
  Queue.Binary.move (table z₀) rfl l

theorem physical (k : Nat) (i : Int) :
    (sender z₀).row (strobe z₀ k) i=
      run (seed z₀) (time z₀ k) (i+↑(time z₀ k)) := rfl

end Rule30.Copper.Track.Fixture
