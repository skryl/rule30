import Rule30.DoubleRelayBobbinTrackPostBugleStockWest

/-! A literal input word contains the two gate bits, a unary
distance and an arbitrary tape of KEEP/TOGGLE instructions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)
open Flight (marker report)
open Flight (permit value)

def board (k : Nat) (s : List Bool) (a b : Bool) : Row := fun j =>
  if j<160+↑k then control k (held s) (j-(160+↑k))
  else if j=161+↑k then true
  else if j=162+↑k then a
  else if j=164+↑k then b
  else false

def readCode : List Bool → Nat × List Bool
  | [] => (1,[])
  | false::s => (1,s)
  | true::w => ((readCode w).1+1,(readCode w).2)

def hops (w : List Bool) := (readCode (w.drop 2)).1
def orders (w : List Bool) := (readCode (w.drop 2)).2
def pack (k : Nat) (s : List Bool) (a b : Bool) :=
  a::b::(List.replicate k true ++ false::s)

def input (w : List Bool) := board (hops w) (orders w) (permit w) (value w)
def origin (w : List Bool) := -(margin (hops w) (held (orders w)):Int)

def encoding : Encoding where
  left := Selvedge.left
  right := ⟨[false],by decide⟩
  start := origin
  data w := List.ofFn (fun i : Fin (width (hops w) (orders w)) => input w (origin w+i.val))

theorem positive (w : List Bool) : 0<hops w := by
  unfold hops
  cases w.drop 2 with
  | nil => exact Nat.zero_lt_succ _
  | cons b z => cases b <;> simp [readCode]

theorem parsed (k : Nat) (s : List Bool) :
    readCode (List.replicate k true ++ false::s)=(k+1,s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,readCode,ih]

theorem decoded (k : Nat) (s : List Bool) (a b : Bool) :
    input (pack k s a b)=board (k+1) s a b := by
  rw [input,hops,orders]
  change board (readCode (List.replicate k true ++ false::s)).1
    (readCode (List.replicate k true ++ false::s)).2 a b=_
  rw [parsed]

theorem ready (k : Nat) (s : List Bool) (a b : Bool) :
    Launch (board k s a b) k (held s) a b := by
  constructor
  · intro j l
    rw [Post.source,view,board,if_pos (by omega),
      show (160:Int)+↑k+j-(160+↑k)=j by omega]
  all_goals
    rw [Post.source,view,board]
    repeat' first | rfl | omega | split

theorem difference (k : Nat) (s : List Bool) (a b c d : Bool) (j : Int) :
    board k s a b j≠board k s c d j ↔
      (j=162+↑k ∧ a≠c) ∨ (j=164+↑k ∧ b≠d) := by
  rw [board,board]
  repeat' split
  all_goals simp_all <;> omega

theorem realize (w : List Bool) : encoding.row w=input w := by
  funext j
  rw [Encoding.row]
  simp only [encoding,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  next l =>
    exact (literal _ _ _ l).trans
      (west (ready _ _ _ _) (positive w) j l).symm
  split
  next l =>
    rw [show origin w+↑(j-origin w).toNat=j by omega]
  next l =>
    have f : 165+(hops w:Int)≤j := by unfold origin at *;unfold width at *;omega
    rw [input,board,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp [Period.read]

theorem length (w : List Bool) :
    (encoding.data w).length≤450521*hops w+970396*(orders w).length+1155015 := by
  rw [encoding,List.length_ofFn]
  exact budget _ _

theorem complete (k : Nat) (s : List Bool) (a b dense : Bool) (t : Nat) :
    report dense (encoding.row (pack k s a b)) t ↔
      ∃n<s.length,accum s (a && b) (n+1)=true ∧ t=slot (k+1) n := by
  rw [realize,decoded]
  exact exactReport (ready _ _ _ _) (Nat.zero_lt_succ _) _ _

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
