import Rule30.WatchHeadCanalSluiceClock

/-! The input determines one finite word between a period-143
western tail and a blank eastern tail. Both endpoints of this
word are common to the entire family of a given input length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)

def flags : Word → Word × Bool
  | [_,_,c] => ([],c)
  | x::_::_::_::w => let v := flags w; (x::v.1,v.2)
  | _ => ([],false)

theorem recover (xs : Word) (c : Bool) : flags (raw xs c)=(xs,c) := by
  induction xs with
  | nil => rfl
  | cons x xs h => rw [raw,flags,h]

def room : Int := ↑(Fast.raw program).length+2

private theorem agedRoom (q : Fast.Clock) (r : Int) (h : Flare.Focus.origin q r)
    (e : Nat) : Flare.Focus.origin (Flare.Focus.age q e) r :=
  ⟨h.1,fun i hi => Flare.Focus.blank q r h (q.P*e) i hi⟩

theorem enough (xs : Word) : Flare.Focus.origin (basis xs) room :=
  agedRoom origin room (Flare.Focus.room (Fast.raw program)) (alignment xs)

def width (m : Nat) := (room-origin.tap (24*m+47)+(station m).point+
  ↑(station m).ticks-(station m).edge).toNat

private theorem dark (q : Inlet) (r : Int) (a : Flare.Focus.origin q.ref r)
    (i : Int) (h : r-q.shift≤i) : q.physical i=false := by
  have l : q.ref.tap (q.address+1)≤q.ref.d := by unfold Fast.Clock.tap;omega
  have g := a.1
  rw [q.upper i (by unfold Inlet.shift at h;omega)]
  exact Flare.Focus.blank _ r a _ _ (by omega)

theorem blankTail (xs : Word) (c : Bool) (i : Int)
    (h : (station xs.length).edge+↑(width xs.length)≤i) : physical xs c i=false := by
  apply dark (inlet xs c) room (enough xs)
  change room-((basis xs).tap (address xs+1)-ray xs)≤i
  have a : address xs+1<24*xs.length+47 := by
    have := bound xs
    unfold address index
    omega
  have l := origin.decreasing a
  rw [basis,Flare.Focus.location]
  unfold ray mouth travel
  unfold width at h
  omega

structure Strip where
  x : Row
  low : Int
  size : Nat
  west : Flare.Base x low 47
  east : ∀i, low+↑size≤i → x i=false

def Strip.code (f : Word → Strip) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => Flare.bit (46-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start a := (f a).low
  data a := List.ofFn fun i : Fin (f a).size => (f a).x ((f a).low+↑i.val)

theorem Strip.encoded (f : Word → Strip) (w : Word) : (Strip.code f).row w=(f w).x := by
  funext i
  rw [Encoding.row]
  dsimp only [Strip.code]
  split
  · rename_i h
    rw [(f w).west i h]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f w).low+↑(i-(f w).low).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [(f w).east _ (by omega)]
  simp [Watched.code,Period.read]

theorem Strip.width (f : Word → Strip) (w : Word) :
    ((Strip.code f).data w).length=(f w).size := List.length_ofFn

def paint (xs : Word) (c : Bool) : Strip :=
  ⟨physical xs c,(station xs.length).edge,width xs.length,(inlet xs c).base,blankTail xs c⟩

def strip (w : Word) := paint (flags w).1 (flags w).2
def code := Strip.code strip

theorem encoded (xs : Word) (c : Bool) : code.row (raw xs c)=physical xs c := by
  rw [code,Strip.encoded,strip,recover];rfl

theorem footprint (xs : Word) (c : Bool) :
    code.start (raw xs c)=(station xs.length).edge ∧
    (code.data (raw xs c)).length=width xs.length := by
  change (strip (raw xs c)).low=_ ∧ _
  rw [code,Strip.width,strip,recover]
  dsimp only [paint]
  exact ⟨Eq.refl _,Eq.refl _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
