import Rule30.DoubleRelayBobbinTrackPostDovetailWord

/-! One numerical transition constructs the shared tape and all appointment records. It has no access to the eastern choice. Low bits are append-only and a logarithmic stage bound recovers every western site. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Writer
variable {α : Type} (s : Service α)

private theorem same {x y : Clock} (a : x.x=y.x) (b : x.d=y.d) (p : x.P=y.P)
    (e : x.E=y.E) (l : x.B=y.B) : x=y := by
  cases x;cases y
  simp only at a b p e l
  subst_vars
  rfl

private theorem congruent (a : α) {t u : Tile} (p : t.stop=u.stop)
    (e : t.cord (s.east a)=u.cord (s.east a)) :
    t.clock s a=u.clock s a := by
  refine same (x:=t.clock s a) (y:=u.clock s a) ?_ rfl rfl rfl ?_
  · exact e
  change (fun j => 923+t.stop+2*(s.period a*2^j))=
    (fun j => 923+u.stop+2*(s.period a*2^j))
  rw [p]

theorem clock {n : Nat} {t : Tile} (l : n≤t.stop) (a : α) :
    (tile (store n t)).clock s a=t.clock s a :=
  congruent s a (horizon l) (restored l _)

def first := store 0 ⟨0,fun _=>false⟩

/-- Neither operation takes the eastern input as an argument. -/
def appointment (z : Nat) : Record := (tile z).order s (s.visit (stage z)) (stage z)

def advance (z : Nat) :=
  store (stage z+1) ((tile z).issue s (s.visit (stage z)) (stage z))

def state : Nat → Nat
  | 0 => first
  | n+1 => advance s (state n)

theorem ticket {n : Nat} {t : Tile} (l : n≤t.stop) :
    appointment s (store n t)=t.order s (s.visit n) n := by
  rw [appointment,counter l,Tile.order,Tile.index,horizon l,clock s l]
  rfl

theorem next {n : Nat} {t : Tile} (l : n≤t.stop) :
    advance s (store n t)=store (n+1) (t.issue s (s.visit n) n) := by
  have k := ticket s l
  rw [appointment,counter l] at k
  rw [advance,counter l,Tile.issue,Tile.output,k,clock s l]
  rfl

theorem runState (n : Nat) : state s n=store n (s.tile n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,ih,next s (s.extent n)];rfl

theorem report (n : Nat) : appointment s (state s n)=s.stamp n := by
  rw [runState,ticket s (s.extent n)]
  rfl

theorem literal (n i : Nat) (l : i<width (s.tile n)) :
    (state s n).testBit i=s.west (37-↑i) := by
  rw [runState,low i l]
  exact s.fixed n _ _ (by unfold Tile.limit Tile.edge;unfold width at l;omega)

theorem append (n i : Nat) (l : i<span (state s n)) :
    (advance s (state s n)).testBit i=(state s n).testBit i := by
  rw [runState,space (s.extent n)] at l
  have v := (s.progress n).1
  change (state s (n+1)).testBit i=_
  rw [literal s n i l,literal s _ _ (by unfold width at *;omega)]

theorem install (n : Nat) (a : α) :
    (tile (state s n)).cord (s.east a)=(s.tile n).cord (s.east a) := by
  rw [runState,restored (s.extent n)]

def bit (i : Nat) := (state s (i.log2+1)).testBit i

theorem correct (i : Nat) : bit s i=s.west (37-↑i) := by
  have h := s.enough i
  exact literal s _ _ (by unfold width;unfold Service.pulse at h;omega)

theorem generated (a : α) (i : Int) (l : i<38) :
    s.row a i=bit s (37-i).toNat := by
  rw [s.common a i l,correct,show (37:Int)-↑(37-i).toNat=i by omega]

end Writer

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
