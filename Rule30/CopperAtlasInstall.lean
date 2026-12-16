import Rule30.CopperAtlasStage

/-! Fit the Dart contact once. Injectivity on right-finite moving half-lines recovers the entire earlier physical bank on that same orbit. -/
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

def target := advanceBank (stage p w) (lag p w a b)
def links := tick p w a b + 2*(stage p w).period +
    stride p w*age (stop p w a b) [] + 1

def layout : Dart.Socket where
  c := target p w a b
  bound := height p w+↑(rawSize p w)
  stop i h := by
    change frame (stage p w).x (period p w*_) i=false
    rw [clear p w _ _ (by omega)]
    exact (q p w).north _ (show ↑(rawSize p w)≤i-height p w by omega)
  pos := by have := elevated p w;omega
  time := tick p w a b
  links := links p w a b
  safe := by
    change tick p w a b + 2*(stage p w).period<links p w a b
    unfold links;omega

def seed := (layout p w a b).seed a b
def date := (layout p w a b).alarm a
def origin := (layout p w a b).upper a-↑(tick p w a b)
def header := origin p w a b+height p w

theorem finite : Edge.Finite (seed p w a b) :=
  ⟨_,(layout p w a b).support a b⟩

theorem strict : 0<origin p w a b := by
  let s := layout p w a b
  have h : tick p w a b+2*s.c.period<s.links := s.safe
  have z : 0<Dart.east (s.g a) := by unfold Dart.east;split <;> decide
  change 0<s.upper a-↑(tick p w a b)
  unfold Dart.Socket.upper Dart.Socket.base Dart.port;omega

theorem translated {x : Row} (h : Edge.Finite x) (d : Int) : Edge.Finite (Copper.place x d) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n-d,fun j g => e _ (show n<d+j by omega)⟩

theorem limited : Edge.Finite (stage p w).x := by
  refine ⟨height p w+↑(rawSize p w),?_⟩
  intro i l
  rw [top p w _ (by omega)]
  exact (q p w).north _ (show ↑(rawSize p w)≤i-height p w by omega)

theorem old (i : Int) (l : origin p w a b<i) :
    frame (seed p w a b) (book p w a b) i=(stage p w).x (i-origin p w a b) := by
  let d := -origin p w a b
  have u := translated (limited p w) d
  rw [show i-origin p w a b=d+i by unfold d;omega]
  change _=Copper.place (stage p w).x d i
  refine Edge.previous ((finite p w a b).frame _) u
    (a:=origin p w a b+1) (t:=lag p w a b) ?_ i (by omega)
  intro j g
  let s := layout p w a b
  have e : s.base a+(j+↑(tick p w a b))=d+j := by
    unfold d origin Dart.Socket.upper;change s.base a+_= -(0-s.base a-_) + _;omega
  have n : 0<d+j := by unfold d;omega
  rw [←Ruler.add,ordered,shiftFrame,frame]
  change run (s.seed a b) s.time (j+↑(tick p w a b))=_
  rw [s.installed,Dart.Socket.board,Copper.place,e,Dart.same _ _ _ _ (by omega),
    Dart.lane,if_pos n]
  rfl

end Rule30.Copper.Atlas
