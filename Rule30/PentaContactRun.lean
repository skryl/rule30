import Rule30.PentaContact

/-! The appointed sample and every earlier head and empty sample
can be recovered directly by running the reader on the translated
installation. There is no need to splice two physical orbits. -/
namespace Rule30.Penta.Contact
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (board)
open Observer (row hands visit)
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n k : Nat)

def back := Beam.east (mounted c p w n k) (-shift c p w n k)

theorem frame {r : Nat} (l : r≤3*n+2) (u : Nat) :
    Ruler.frame (back c p w n k) u ((board c w).tap r)=
    Ruler.frame (row c w) u ((board c w).tap r) := by
  have g : (board c w).tap (3*n+2)≤(board c w).tap r := by
    rcases Nat.eq_or_lt_of_le l with rfl|e
    · exact Int.le_refl _
    exact Int.le_of_lt ((board c w).decreasing e)
  rw [Ruler.frame,back,Beam.translate,Int.sub_neg,retained c p w n k _ _ g]
  rfl

theorem synchronized {m : Nat} (l : m≤n+1) :
    hands c p w (back c p w n k) m=hands c p w (row c w) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hands,hands,ih (by omega),Observer.high,Observer.high,Observer.empty,Observer.empty]
    simp only [visit,frame c p w n k (r:=3*m+1) (by omega),frame c p w n k (r:=3*m+2) (by omega)]

theorem actualRead :
    Observer.empty (board c w) (back c p w n k)
      (hands c p w (back c p w n k) n) n k=true ↔ line p w n=[] := by
  rw [synchronized c p w n k (by omega),Observer.empty,visit,frame c p w n k (Nat.le_refl _)]
  exact Observer.actual ..

theorem left (i : Int) (l : i<13) :
    mounted c p w n k i=bit (38+i) := by
  let t := Observer.date c p w n k
  have g : Base (mounted c p w n k) 13 51 :=
    (Pin.ready t).exterior (Pin.cover ..) (Nat.zero_le t)
  rw [g _ l,show 51+(i-13)=38+i by omega]

theorem right (i : Int)
    (g : (↑(TrackOrigin.tag c w).length:Int)+1+shift c p w n k<i)
    (h : Pin.place (Observer.date c p w n k)-↑(Observer.date c p w n k)≤i) :
    mounted c p w n k i=false := by
  rw [mounted,Pin.connect,Pin.install,if_neg (by omega),Pin.sender,Beam.east,
      Observer.row,TrackOrigin.literalRow]
  exact TrackOrigin.tail _ _ _ (by unfold shift at g;omega)

end Rule30.Penta.Contact
