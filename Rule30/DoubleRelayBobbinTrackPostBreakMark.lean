import Rule30.DoubleRelayBobbinTrackPostBreakPair
import Rule30.Simulation

/-! A literal horizontal word at the advancing breach that never
occurs anywhere on the quiet periodic row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (wall medium Held)
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (walk)
set_option Elab.async false

def mark (a : Int) : Detector :=
  ⟨a-11,[false,true,true,true,true,false,false,true,false,false,false],by decide⟩

def window (j : Fin 120) (t : Fin 11) :=
  walk (word (stock j.val) 0 (11+2*t.val)) t.val%2^11

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem check : ∀(j : Fin 120) (t : Fin 11),window j t≠158 := by
  decide +kernel

theorem on_wall {m : Int} {x : Row} (h : Held x m) : (mark m).fires x := by
  have e : (mark 0).fires wall := by unfold Detector.fires mark;decide +kernel
  intro j
  have a : j.val<11 := j.isLt
  change x (m-11+↑j.val)=_
  rw [h _ (by omega),medium,show m-11+↑j.val-m=0-11+↑j.val by omega]
  exact e j

theorem ahead {x : Row} {m a : Int} (h : Held x m) (k : Nat) (l : m=a+3*↑k) :
    (mark a).fires (run x (11*k)) := by
  have g := (h.forever k).1
  rw [show m-3*↑k=a by omega] at g
  exact on_wall g

theorem packed {a : Int} {x : Row} (h : (mark a).fires x) :
    word x (a-11) 11=158 := by
  have e : (mark 0).fires wall := by unfold Detector.fires mark;decide +kernel
  rw [Cable.Ferry.matchWord (y:=wall) (b:=-11) (by
    intro j l u
    let i : Fin 11 := ⟨j.toNat,by omega⟩
    rw [show j=(i.val:Int) by dsimp [i];omega]
    exact (h i).trans (e i).symm)]
  decide +kernel

theorem quiet (m a : Int) (t : Nat) : ¬(mark a).fires (run (stock m) t) := by
  intro h
  have g := packed h
  let k := t/11
  let r : Fin 11 := ⟨t%11,by omega⟩
  let i := a-11-↑r.val
  let s := m-3*↑k
  let j : Fin 120 := ⟨((s-i)%120).toNat,by omega⟩
  have m1 : (s-i)%120=↑j.val := by dsimp [j];omega
  have u : t=11*k+r.val := by dsimp [k,r];omega
  rw [u,run_add,rides,show a-11=i+↑r.val by dsimp [i];omega,
    Cable.Dual.Guard.move _ _ _ (w:=11+2*r.val) (by omega),
    Cable.Ferry.matchWord (y:=stock j.val) (b:=0) (by
      intro z l b
      rw [stock,stock,show (m-3*↑k-2-(i+z))%120 =
        ((j.val:Int)-2-(0+z))%120 by unfold s at m1;omega])] at g
  exact check j r g

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
