import Rule30.PentaVeilReceiver

/-! The same translated orbit supplies every earlier mask and the
actual generated singleton read. A full-period repeat witnesses the
difference of strict histories for opposite public appointments. -/
namespace Rule30.Penta.Veil.Past
open Rotor.Front.Pair.Compass.Queue (Panel)
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
variable (q : Panel) (s k r : Nat)

variable {q : Panel} {s s' k i r : Nat} {d d' : Bool} {p p' : CTS.Program} {w w' : List Bool}

theorem masks (known : Loaded q w s) (h : line p w k=[d]) (l : i<k)
    (r : Nat) (polarity : Bool) :
    let y := localRow q s k r polarity
    let t := opening p q y w.length i
    let v := write p q y t
    ∀j<v.length, keyAt q y (origin t) (width t) v.length j=
      mask q w.length s (width t+j) := by
  dsimp only
  have e := retained q s k r polarity
  have a := bounds known h l
  rw [openings known h e (Nat.le_of_lt l),e.write p (by rw [a.1];omega)]
  intro j b
  have f := earlier_live p w i (reached h (Nat.le_of_lt l))
  have g := layout p q w known i f
  have u := (certified p q w known i f).1.1
  rw [e.key _ _ _ _ (by have := a.2;omega),slotTime,g.2.2.1]
  exact measured q _ _ _ _ _ (by rw [g.2.1];exact u) b

theorem previousHead (known : Loaded q w s) (h : line p w k≠[]) (l : w.length≤k) :
    let r := atSlot p q w s k
    time q (r-period k)<time q r ∧
      contact q s k (r-period k)=(line p w k).head?.getD false := by
  have e := enough known h l
  exact ⟨sooner q k _ e,(previous q s k _ e).trans (authentic known h)⟩

theorem separate (known : Loaded q w s) (known' : Loaded q w' s')
    (h : line p w k=[d]) (h' : line p' w' k=[d']) (l : w.length≤k) (diff : d≠d')
    (e : atSlot p q w s k=r) (e' : atSlot p' q w' s' k=r) :
    Pin.past (q.stream s) (time q r) (pos q k r)≠
      Pin.past (q.stream s') (time q r) (pos q k r) := by
  have v : line p w k≠[] := by simp [h]
  have f := enough known v l
  have x := authentic known v
  have y := authentic known' (show line p' w' k≠[] by simp [h'])
  rw [e] at f
  rw [e,h] at x
  rw [e',h'] at y
  apply distinct q s k r f
  rw [x,y]
  exact diff

end Rule30.Penta.Veil.Past
