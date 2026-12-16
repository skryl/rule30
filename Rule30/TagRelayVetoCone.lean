import Rule30.TagRelayVetoFixed

/-! An infinite periodic installation from two literal cells, with
pointwise equality to the common-background experiment throughout
a spacetime cone containing every installed return. -/
namespace Rule30.TagRelay.Veto.Pins
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Fir (view)
open Ivy.Fifo (Word)
open Birch (Exterior Returns)

def pack (y : Row) (n d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => face y false false (-1-↑(n+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := Serial.east
  start _ := -↑n
  data w := List.ofFn fun i : Fin (n+47) =>
    face y (Prefix.digitOne w) (Prefix.digitTwo w) (-↑n+↑i.val)

theorem exterior (r s : Nat) : ∃n d,0<d ∧ Exterior (face (west r s) false false) n d := by
  let x := board r s false false
  have z : Returns (view x (-1)) (78+period*done r s) (period*5) := by
    intro j l
    rw [Fir.view_run,Fir.view_run,view,view,Nat.add_assoc,←Nat.mul_add,run_add,run_add _ 78]
    have g : Loaded (run x 78) r s false false := loaded r s false false
    have h := (g.turn (done r s+5)).base (-1+j) (by omega)
    rw [(cyclic r s).same] at h
    exact h.trans ((g.turn (done r s)).base _ (by omega)).symm
  obtain ⟨n,d,l,_,h⟩ := z.exterior (by decide)
  refine ⟨n+1,d,l,fun k => ?_⟩
  have e := h k
  rwa [view,view,show (-1:Int)+(-1-↑(n+k+d))= -1-↑(n+1+k+d) by omega,
    show (-1:Int)+(-1-↑(n+k))= -1-↑(n+1+k) by omega] at e

theorem installed {y : Row} {n d : Nat} (l : 0<d) (e : Exterior (face y false false) n d) (w : Word) :
    (pack y n d l).row w=face y (Prefix.digitOne w) (Prefix.digitTwo w) := by
  funext j
  rw [Encoding.row]
  simp only [pack,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(n+(-↑n-j-1).toNat)=j by omega,
      face,face,if_pos (by omega),if_pos (by omega)]
  split
  · rw [show -(↑n:Int)+↑(j- -↑n).toNat=j by omega]
  rw [blank _ _ _ _ (by omega)]
  simp [Serial.east,Period.read]

theorem literalProgram (r s : Nat) :
    ∃e : Encoding,e.right=Serial.east ∧ ∀a b,(e.row (seed r s a b))=board r s a b := by
  obtain ⟨n,d,l,h⟩ := exterior r s
  refine ⟨pack (west r s) n d l,rfl,fun a b => ?_⟩
  obtain ⟨_,_,p,q⟩ := Prefix.parse r s a b
  rw [installed l h,p,q]
  rfl

end Rule30.TagRelay.Veto.Pins

namespace Rule30.TagRelay.Veto.Prefix
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Fir (view)
open Radix.Station (deck circuit)

variable {j : Int}

private theorem start (p : Radix.Control) (y : Row) (l : j<0) (u : -53932≤j) :
    Launch low j=circuit p y j := by
  rw [circuit,Launch,Launch]
  apply batchSame send outgoing l
  intro z a _
  change j+19*↑(25:Nat)≤z at a
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro s p _
    rw [view,view,arm,if_neg (by unfold rail;omega)]
  rfl

theorem agree (r s n k : Nat) {j : Int} (h : k≤n) (l : j<0) (u : -53932-69537*↑(n-k)≤j) :
    Stock.tape (script r s) n k j=deck (program r s) k j := by
  let y := Stock.tape (script r s) n k
  have g : Stock.Ready (Holly.pack y 0) (script r s) n k 0 := Holly.packed _ _
  have w : Holly.pack y 0 j=Stock.tape (script r s) n k j := g.base _ l
  rw [←w,Radix.Station.installed _ _ j l]
  by_cases e : k=n
  · subst k
    rw [g.end.base _ l]
    exact start _ _ l (by omega)
  have t : Radix.Station.Round (Holly.pack y 0) 0 (program r s k) (Stock.tape (script r s) n (k+1)) :=
    g.round (by omega)
  rw [t.base _ l]
  apply Radix.Station.same _ l
  intro a b c
  exact agree r s n (k+1) (j:=a) (by omega) c (by omega)
termination_by n-k

def reach (n : Nat) : Int := -54010-69537*↑n

theorem sameRow (r s n : Nat) (a b : Bool) (l : reach n≤j) :
    board r s n a b j=Pins.board r s a b j := by
  rw [board,Pins.board,Pins.face,Pins.face]
  split
  · apply batchSame _ Pins.safe (by omega)
    intro i h u
    rw [show Pins.commands.length=6 by decide] at h
    exact agree r s n 0 (by omega) u (by unfold reach at l;omega)
  rfl

theorem cone (r s n : Nat) (a b : Bool) (t : Nat) (l : reach n≤j-↑t) :
    run (board r s n a b) t j=run (Pins.board r s a b) t j := by
  apply light_cone
  intro k h _
  exact sameRow _ _ _ _ _ (by omega)

end Rule30.TagRelay.Veto.Prefix
