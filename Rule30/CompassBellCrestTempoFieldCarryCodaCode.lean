import Rule30.CompassBellCrestTempoFieldCarryCodaFilter

/-! One period-101 exterior and blank eastern exterior work for all tapes
and any specified count of additional productive returns. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)



def phase (n : Nat) : Int := 100-10*↑(Recur.anchor n)
def quota (n : Nat) := 8800+7*Recur.anchor n
def width (n : Nat) := quota n+((phase n-↑(quota n))%101).toNat
def last (w : Word) (d : Nat) := 6*(Duet.data w).length+d
def controls (w : Word) := Duet.wire (Duet.west (Duet.data w)) (Duet.east (Duet.data w))

def code (d : Nat) : Encoding where
  left := Oak.left
  right := ⟨[false],by decide⟩
  start w := -↑(width (last w d))
  data w := List.ofFn fun i : Fin (width (last w d)+2) =>
    start (controls w) (last w d) (-↑(width (last w d))+↑i.val)

theorem budget (n : Nat) :
    73088+1044547*n≤width n ∧ width n≤73188+1044547*n := by
  unfold width quota Recur.anchor period
  omega

theorem aligned (n : Nat) : (phase n-↑(width n))%101=0 := by
  unfold width
  omega

theorem fixed (m : Menu) (n : Nat) (i : Int) (l : i< -↑(width n)) :
    start m n i=Oak.left.read (-↑(width n)-i-1).toNat := by
  have g : Oak.Base (start m n) (-↑(quota n)) (phase n) := by
    rw [quota,show -(↑(8800+7*Recur.anchor n:Nat):Int)= -8800-7*↑(Recur.anchor n) by omega]
    exact past m n
  have h : quota n≤width n := by unfold width;omega
  rw [g _ (by omega),Oak.left_read]
  exact bit.same (by have := aligned n;omega)

attribute [local irreducible] width

theorem launch (w : Word) (d : Nat) :
    (code d).row w=start (controls w) (last w d) := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (fixed _ _ _ (by assumption)).symm
  split
  · rw [show -(↑(width (last w d)):Int)+↑(i- -↑(width (last w d))).toNat=i by omega]
  have h : 1<i := by omega
  simp [Period.read,start,show ¬i<0 by omega,show i≠1 by omega]

theorem cost (w : Word) (d : Nat) :
    ((code d).data w).length≤73190+1044547*(24*w.length+6+d) := by
  rw [code]
  simp only [List.length_ofFn]
  have p := budget (last w d)
  have q := Duet.size w
  unfold last at *
  omega

theorem live (w : Word) (d k : Nat) (l : k≤last w d) :
    Contacts (run ((code d).row w) (period*k+8614)) (-8614)
      (Chime.current (Duet.tape (Duet.data w)) k) (Chime.menu (Duet.tape (Duet.data w)) k) := by
  rw [launch,Chime.current,Duet.menu]
  exact contact _ l

theorem marked (w : Word) (d k : Nat) (l : k≤last w d) :
    Choral.raw ((code d).row w) k=true ↔
      Chime.target.marked (Chime.go (Duet.entry w) (Chime.date (Duet.tape (Duet.data w)) k+1)) := by
  rw [launch,raw _ l]
  exact (Duet.visits w k).2.2.2.2.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
