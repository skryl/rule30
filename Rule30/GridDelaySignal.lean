import Rule30.GridDelaySupply

/-!
At the first non-idle contact the receiver has exactly the state of
the waiting clock. The next seventeen ticks at every negative ray
depend only on that state and the authenticated 34-cell pulse.
-/
namespace Rule30.Grid.DelayWord.Supply
open ForwardLoom.Weave (tip pair)
open HiddenTile (Strip)
open Ruler (frame)
open Increment (Digit raw)
open Reservoir (ref tap spacing)

variable {y : Row} {a : Digit} {t : Nat} {s : Bool}

theorem contact_wait (h : Contact y t s) (z : ∀ i<0, y i=ref a i) (v : Nat) (l : v≤t) :
    ∀ i<0,frame y v i=frame (ref a) v i := by
  induction v with
  | zero => rw [Ruler.origin,Ruler.origin];exact z
  | succ v ih =>
    have k (j : Int) (b : j<2) : frame y v j=frame (ref a) v j := by
      by_cases c : j<0
      · exact ih (by omega) _ c
      have u := h.1 v (by omega) j.toNat (by omega)
      have r := Reservoir.pair_at a v j.toNat (by omega)
      rw [show (0:Int)+↑j.toNat=j by omega] at u r
      exact u.trans r.symm
    intro i b
    rw [HiddenTile.advance,HiddenTile.advance,k _ (by omega),k _ (by omega),k _ (by omega)]

/-- A finite light-cone calculation, used only to compare observations.
The actual row runs from time zero without a replacement. -/
def snapshot (a : Digit) (s : Bool) (t : Nat) : Row :=
  fun i => if i<0 then frame (ref a) t i else (tip s).testBit i.toNat

theorem after (h : Contact y t s) (z : ∀ i<0, y i=ref a i) (d : Nat)
    (i : Int) (l : i+2*↑d<34) :
    frame y (t+d) i=frame (snapshot a s t) d i := by
  rw [Ruler.add,frame,frame]
  apply light_cone
  intro j _ u
  by_cases b : j<0
  · rw [snapshot,if_pos b,contact_wait h z _ (Nat.le_refl _) _ b]
  have q := h.2 j.toNat (by omega)
  rw [show (0:Int)+↑j.toNat=j by omega] at q
  rw [snapshot,if_neg b,q]

theorem original (x u v : Word) (k : Nat) (a : Digit) (i : Int) (l : i<0) :
    row x u v k a i=ref a i := by rw [row,mount,if_pos l]

theorem generated (x u v : Word) (e : x.length=u.length) (k : Nat) (a : Digit)
    (d : Nat) (i : Int) (l : i+2*↑d<34) :
    frame (row x u v k a) (time x u v k+d) i=
      frame (snapshot a (Drift.direction v) (time x u v k)) d i :=
  after (ready x u v e k a) (original x u v k a) d i l

theorem pulse_shift (a : Digit) (s : Bool) (t j d : Nat) :
    Rightmost (frame (snapshot a s (t+spacing j)) d)
      (frame (snapshot a s t) d) (tap a j) := by
  have r := (Reservoir.rays a).shift j t
  have b := (Reservoir.bounds a j).2
  apply Ruler.front
  constructor
  · rw [snapshot,snapshot,if_pos (by omega),if_pos (by omega)]
    exact r.1
  intro i h
  unfold snapshot
  split
  · exact r.2 i h
  rfl

theorem entry (h : Contact y t s) (z : ∀ i<0,y i=ref a i)
    (p : Digit) (e : t%136=Increment.phase s p%136) :
    Increment.Ready (frame y (t+1)) 0 (Increment.sum a p s) s := by
  have f : ∀ v<t, Strip (frame Reservoir.seed v) 0 2 (pair (17+v)) := by
    intro v _ j l
    rw [Reservoir.above _ _ (by omega)]
    exact Reservoir.idle _ _ l
  have u := Receiver.waiting_pair f (Increment.period a).1 t (Nat.le_refl _)
  have g : Strip (frame y t) (0-↑(5:Nat)) 5 (Receiver.state 5 (raw a) t) := by
    intro i l
    rw [contact_wait h z _ (Nat.le_refl _) _ (by omega)]
    exact u i l
  rw [Receiver.wrapped (by decide) (by decide) (Increment.period a).2,e,
    ←Receiver.wrapped (by decide) (by decide) (Increment.period a).2] at g
  exact (HiddenTile.Pace.join g h.2
    (Receiver.small (Increment.period a).1 _)).next.trim (by decide) (Increment.entry ..)

def digit (x u v : Word) (k : Nat) : Digit :=
  ⟨((Increment.residue v k).val + Order.score0 x u)%4,by omega⟩

theorem phase (x u v : Word) (k : Nat) :
    time x u v k%136=Increment.phase (Drift.direction v) (digit x u v k)%136 := by
  have z := Increment.schedule v k
  simp only [time,digit,Increment.phase] at *
  omega

theorem live (x u v : Word) (e : x.length=u.length) (k : Nat) (a : Digit) :
    Increment.Ready (frame (row x u v k a) (time x u v k+1)) 0
      (Increment.sum a (digit x u v k) (Drift.direction v)) (Drift.direction v) :=
  entry (ready x u v e k a) (original x u v k a) _ (phase ..)

theorem write (x u v : Word) (e : x.length=u.length) (k : Nat) (a : Digit) :
    let t := time x u v k
    let z := row x u v k a
    let s := Drift.direction v
    let q := Increment.sum a (digit x u v k) s
    let b := Increment.add q s
    let d := frame z (t+1) (-6)
    let f := frame z (t+1) (-7)
    Increment.Holds (frame z (t+1)) 0 q ∧ frame z (t+2) (-3)=(!s) ∧
    Increment.Holds (frame z (t+9)) 0 b ∧
    frame z (t+9) (-6)=Tape.first q s d ∧ frame z (t+9) (-7)=Tape.second q s d f ∧
    frame z (t+10) (-6)=(Tape.first q s d ^^ decide (b.val≠0)) := by
  have l := live x u v e k a
  have f := (Increment.effect l).1
  have w := Tape.nonlinear l
  dsimp only at w
  rw [←Ruler.add] at w f
  have g := Tape.test w.1
  rw [←Ruler.add,w.2.1] at g
  exact ⟨Increment.holds l,f,w.1,w.2.1,w.2.2,g⟩

end Rule30.Grid.DelayWord.Supply
