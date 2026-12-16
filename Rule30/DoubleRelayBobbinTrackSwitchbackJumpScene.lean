import Rule30.DoubleRelayBobbinTrackSwitchbackJumpLogic

/-! Six command observations use only a finite trapezoid. Two
spatially separate trapezoids can contain independent generated
heads without preparing different command dates. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}


namespace Circuit
open Rotor.Front.Pair.Compass Queue.Flare Penta
variable {w : Program} {p a : Bool}

def Source (x : Row) (p a b : Bool) :=
  ∀j : Int,17≤j → j≤2650 → x j=board (fun _=>0) p a b j

theorem Source.mode (h : Source x p a b) : x 19=p := by
  rw [h _ (by decide) (by decide),pins,if_neg (by decide),if_neg (by decide),if_pos (by decide)]

theorem Source.sees (h : Source x p a b) (t : Nat) (l : t≤640) :
    scene x t=Logic.scene p a b t := by
  rw [←sameScene (fun _=>0)]
  funext i
  have z : Logic.ray i≤9 := by unfold Logic.ray; split <;> decide
  unfold scene
  apply light_cone
  intro j g r
  exact h _ (by omega) (by omega)

theorem bounded (p a b : Bool) (n : Nat) (l : n≤5) :
    (Logic.observer (Logic.row p a b) n).date≤640 := by
  let i : Fin 6 := ⟨n,by omega⟩
  rw [Logic.date p a b i]
  exact (by decide +kernel : ∀p a b,∀i : Fin 6,(Logic.calendar p a b i.val).date≤640) p a b i

theorem Source.atHead (h : Source x p a b) (n : Nat) (l : n≤5) :
    observe x n=Logic.observer (Logic.row p a b) n := by
  induction n with
  | zero =>
    rw [observe,Logic.visit,Needle.walk,Needle.walk]
  | succ n ih =>
    let i : Fin 5 := ⟨n,by omega⟩
    have q := Logic.write p a b i
    dsimp only [i] at q
    have g := Nat.le_trans (Nat.le_of_lt q.2.1) (bounded p a b (n+1) l)
    let z := Logic.observer (Logic.row p a b) n
    have e := ih (by omega)
    have r : Logic.observer (Logic.row p a b) (n+1)=
        Needle.advance (Logic.program p) (Logic.scene p a b) n z := by
      dsimp only [z]
      rw [Logic.visit,Logic.visit,Needle.walk]
    have s : observe x (n+1)=Needle.advance (Logic.program p) (scene x) n z := by
      change observe x (n+1)=Needle.advance (Logic.program p) (scene x) n
        (Logic.observer (Logic.row p a b) n)
      rw [←e,observe,observe,h.mode,Needle.walk]
    have d : (Logic.observer (Logic.row p a b) (n+1)).extent =
        z.extent+(Needle.write (Logic.program p) (Logic.scene p a b) n z).length := by
      rw [r];rfl
    rw [d] at g
    have f : Needle.write (Logic.program p) (scene x) n z =
        Needle.write (Logic.program p) (Logic.scene p a b) n z := by
      rw [Needle.write,Needle.write,Needle.head,Needle.head,h.sees _ (bounded p a b n (by omega))]
    rw [r,s]
    dsimp only [Needle.advance]
    rw [f,h.sees _ g]

theorem Source.read (h : Source x p a b) (i : Fin 6) :
    scene x (observe x i.val).date i.val=(Logic.tape p a b i.val).head?.getD false := by
  rw [h.atHead _ (by omega),h.sees _ (bounded _ _ _ _ (by omega)),Logic.head]

theorem Source.writes (h : Source x p a b) :
    let k := (Logic.producer a b).val
    let e := (observe x k).extent
    e≤5 ∧ (observe x (k+1)).extent=6 ∧
    (Needle.write (Logic.program (x 19)) (scene x) k (observe x k))[5-e]?=
      some (Logic.output p a b) := by
  intro k e
  have l : k≤4 := by unfold k;omega
  unfold e
  rw [h.atHead k (by omega),h.atHead (k+1) (by omega),h.mode,Needle.write,Needle.head,
    h.sees _ (bounded _ _ _ _ (by omega))]
  exact Logic.issue p a b

theorem Source.generated (h : Source x p a b) :
    observe x 5=⟨6,640⟩ ∧ run x 1312 1329=Logic.output p a b := by
  refine ⟨(h.atHead 5 (by decide)).trans (Logic.shared ..),?_⟩
  rw [←(Circuit.generated (fun _=>0) p a b).2.2.2.2]
  apply light_cone
  intro i g r
  exact h _ (by omega) (by omega)

theorem source (w : Program) (p a b : Bool) : Source (board w p a b) p a b := by
  intro i l _
  rw [east _ _ _ _ _ (by omega),east _ _ _ _ _ (by omega)]

end Circuit
end Rule30.TrackChime.Switchback.Fork.Jump
