import Rule30.CyclicBankPairs
import Rule30.HiddenTileTraversal

/-! An active scan of variable-length generated tapes. Use the
HiddenTile.Pace speed choices and Balance termination strip. For
each input pair, 17 packets give the period-aligned read schedule.
The first two carry the data, the third cancels the low contribution,
and nine more amplify the high contribution. Three leading packets
per pair allow all pending writes to reach one stationary reader. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

abbrev Pair := CyclicBank.Pair
abbrev Input := List Pair

def record (p : Pair) : List Bool :=
  p.1 :: p.2 :: (!p.2) :: (List.replicate 9 p.1 ++ List.replicate 5 false)

def high (w : Input) := (w.map Prod.fst).count true
def records (w : Input) := w.flatMap record
def guard (n : Nat) := List.replicate (3*n) false
def front (n : Nat) (u : Input) := guard n ++ records u
def media (w : Input) := front w.length w
def tracks (w : Input) := path (media w)
def runway (w : Input) := tracks w ++ Balance.blanks 17
def pieces (w : Input) := runway w ++ Balance.tail

theorem sizes (p : Pair) :
    (record p).length=17 ∧ (record p).count true=1+10*p.1.toNat := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide

theorem storage (w : Input) :
    (records w).length=17*w.length ∧ (records w).count true=w.length+10*high w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p w ih =>
    rw [show records (p::w)=record p++records w by rfl,List.length_append,List.count_append,
      (sizes p).1,(sizes p).2,ih.1,ih.2,List.length_cons]
    unfold high
    rw [List.map_cons,List.count_cons]
    cases p.1 <;> simp <;> omega

theorem mounted (n : Nat) (u : Input) :
    (front n u).length=3*n+17*u.length ∧
    (front n u).count true=u.length+10*high u := by
  simp [front,guard,List.count_append,List.count_replicate,(storage u).1,(storage u).2]

theorem parameters (w : Input) :
    (media w).length=20*w.length ∧ (media w).count true=w.length+10*high w := by
  have e := mounted w.length w
  unfold media
  exact ⟨by omega,e.2⟩

theorem bankSize (w : Input) :
    width (tracks w)=16560*w.length ∧ ticks (tracks w)=14297*w.length+170*high w ∧
      offset (tracks w)%17=0 := by
  have h := complete (tracks w)
  unfold tracks at *
  rw [Pace.length,duration,(parameters w).1,(parameters w).2]
  rw [duration,(parameters w).1,(parameters w).2] at h
  omega

theorem shape (w : Input) :
    width (runway w)=16560*w.length+1326 ∧
    ticks (runway w)=14297*w.length+170*high w+1156 ∧ offset (runway w)%17=0 := by
  have a := bankSize w
  have b := Balance.plain 17
  unfold runway
  rw [width_append,ticks_append,offset_append]
  omega

def deadline (n : Nat) := 1394+14297*n
def report (n : Nat) := 1224+14297*n
def port (n : Nat) : Int := -↑(deadline n)
def launch (n : Nat) : Int := 90+2263*↑n

theorem layout (w : Input) :
    launch w.length-↑(width (runway w))=port w.length+158 ∧
    launch w.length-↑(width (pieces w))=port w.length-76 := by
  unfold launch port deadline pieces
  rw [width_append,(shape w).1,show width Balance.tail=234 by decide]
  omega

def raw (w : Input) : Row := fun i =>
  let d := launch w.length
  if i<d then (Balance.image 0 (pieces w)).testBit (i-(d-↑(width (pieces w)))).toNat else
  if i<d+234 then (initial false).testBit (i-d).toNat else lane false 0 (i-d)

theorem installed (w : Input) : Installed (raw w) (launch w.length) (pieces w) := by
  constructor
  · apply Balance.cold
    intro i hi
    dsimp [raw]
    rw [if_pos (by omega),show
      launch w.length-↑(width (pieces w))+↑i-(launch w.length-↑(width (pieces w)))=↑i by omega]
    simp
  intro i hi
  dsimp [raw]
  rw [if_neg (by omega),if_pos (by omega),show launch w.length+↑i-launch w.length=↑i by omega]
  simp

def board (w : Input) : Row := fun i =>
  if i<port w.length then
    Station.rewind 0 (deadline w.length) (port w.length-i-1).toNat
  else raw w i

theorem upper (w : Input) (t : Nat) :
    ∀ i≥port w.length, frame (board w) t i=frame (raw w) t i := by
  apply Ruler.same
  intro i hi
  rw [board,if_neg (by omega)]

end Rule30.CyclicScan
