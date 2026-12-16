import Rule30.PentaPostTape
import Rule30.PentaPulseCone

/-! The original literal is translated west. An initial blank gap of
the input length gives a self-delimiting first reading at site zero.
All later measurements are made there without moving the observer. -/
namespace Rule30.Penta.Post
set_option Elab.async false
open Observer (row)
open TrackOrigin (board)

def endAt (c : CTS.Program) (w : List Bool) := (TrackOrigin.tag c w).length+1
def shift (c : CTS.Program) (w : List Bool) := endAt c w+w.length
def seed (c : CTS.Program) (w : List Bool) : Row :=
  fun i => row c w (i+↑(shift c w))
def distance (c : CTS.Program) (w : List Bool) (r : Nat) :=
  ((shift c w:Int) - (board c w).tap r).toNat

variable (c : CTS.Program) (w : List Bool)

theorem tail (i : Int) (h : -↑w.length<i) : seed c w i=false := by
  rw [seed,row,TrackOrigin.literalRow,shift,endAt]
  exact TrackOrigin.tail c w _ (by omega)

theorem clear : Clear (seed c w) := fun i h => tail c w _ (by omega)

theorem front : seed c w (-↑w.length)=true := by
  rw [seed,row,TrackOrigin.literalRow,shift,endAt,
    show -↑w.length+↑((TrackOrigin.tag c w).length+1+w.length)=
      (↑(TrackOrigin.tag c w).length:Int)+1 by omega]
  exact TrackOrigin.endBit c w

theorem lit : trace (seed c w) w.length=true := by
  let z : Row := fun _ => false
  have a : Rightmost (seed c w) z (-↑w.length) :=
    ⟨by rw [front]; exact (by decide : true ≠ false),fun _ h => tail c w _ h⟩
  have f : ∀t, run z t=z := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  have b := (a.after w.length).1
  rw [f,show -↑w.length+(↑w.length:Int)=0 by omega] at b
  exact (by decide : ∀a : Bool, a≠false → a=true) _ b

theorem early {d : Nat} (h : d<w.length) : trace (seed c w) d=false :=
  TrackOrigin.endsAt (tail c w) d _ (by omega)

theorem base : seed c w (-↑(shift c w))=true := by
  rw [seed,show -↑(shift c w)+(↑(shift c w):Int)=0 by omega,row,TrackOrigin.literalRow]
  exact (TrackOrigin.ready c w).1.1

theorem empty {d : Nat} (h : shift c w < d) : seed c w (-↑d)=false := by
  rw [seed,row,TrackOrigin.literalRow]
  exact (TrackOrigin.ready c w).1.2 _ (by omega)

theorem bounded : Bounded (seed c w) :=
  ⟨shift c w+1,fun _ h => empty c w h⟩

theorem rank (r : Nat) : (distance c w r:Int) = ↑(shift c w) - (board c w).tap r := by
  have a := (Pulse.tap_bounds c w r).2
  rw [distance,Int.toNat_of_nonneg (by omega)]

theorem late (r : Nat) : shift c w < distance c w r := by
  have a := (Pulse.tap_bounds c w r).2
  have b := rank c w r
  omega

theorem earlier {r s : Nat} (h : r<s) : distance c w r < distance c w s := by
  have a := (board c w).decreasing h
  have b := rank c w r
  have d := rank c w s
  omega

theorem view (r t : Nat) :
    read (trace (seed c w)) (distance c w r) t =
      run (row c w) t ((board c w).tap r+↑t) := by
  rw [exact (clear c w)]
  unfold seed
  rw [TrackOrigin.shifted]
  rw [rank]
  change run (row c w) t (↑t - (↑(shift c w)-(board c w).tap r) + ↑(shift c w)) = _
  congr 1
  omega

theorem foretold (r : Nat) :
    trace (seed c w) (distance c w r) = polarity (trace (seed c w)) (distance c w r) 0 := by
  have e := word_at (clear c w) (distance c w r)
  rw [empty c w (late c w r),word,read] at e
  exact (by decide : ∀a b : Bool, (a ^^ b)=false → a=b) _ _ e

end Rule30.Penta.Post
