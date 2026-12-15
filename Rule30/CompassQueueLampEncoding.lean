import Rule30.CompassQueueLampBoard
import Rule30.CompassQueueEncoding

/-! Fixed periodic exteriors, including after the time shift used to
load the initial tape. All finite positions and times are computed
from the indicated tap and capture offset. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Pulse (Word)
open CTS (Program)
open Quad.Glider.Lamp (low left)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem anchor :
    Latched.state 296=(122582,27162) ∧ Latched.state 968=(114093,54324) := by
  decide +kernel

theorem shift (n : Nat) (h : 296≤n) :
    (∀ t,Latched.col (n+672) (t+1)=Latched.col n t) ∧
    (∀ t,Latched.read (Latched.state (n+672)).2 (t+1)=
      Latched.read (Latched.state n).2 t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero =>
    have a : ∀ i : Fin 17, Latched.read 114093 (i.val+1)=Latched.read 122582 i.val ∧
        Latched.read 54324 (i.val+1)=Latched.read 27162 i.val := by decide +kernel
    have g (t : Nat) := a ⟨t%17,Nat.mod_lt _ (by decide)⟩
    simp only [Nat.add_zero,show 296+672=968 by decide,Latched.col,anchor.1,anchor.2]
    exact ⟨fun t => by simpa [Latched.read,Nat.mod_add_mod] using (g t).1,
      fun t => by simpa [Latched.read,Nat.mod_add_mod] using (g t).2⟩
  | succ k ih =>
    rw [show 296+(k+1)=296+k+1 by omega,
      show 296+k+1+672=296+k+672+1 by omega]
    constructor
    · intro t
      rw [Latched.backward (296+k+672) (t+1),Latched.backward (296+k) t,
        ih.1 (t+1),ih.1 t,ih.2 t]
    exact ih.1

theorem shifted (n t : Nat) (h : 296≤n) :
    Latched.col (n+672*t) t=Latched.col n 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+672*(t+1)=n+672*t+672 by omega,(shift _ (by omega)).1,ih]

def lhs (p : Program) (v : Word) (u : Nat) :=
  low ((panel p).P*(launch 0 v+u)+8)+1-672*↑(startTime p v)
def rhs (p : Program) (v : Word) (k u : Nat) := origin p v k u+stop p

def edge : Period where
  bits := List.ofFn fun i : Fin 816 => Latched.col (296+i.val) 0
  positive := by rw [List.length_ofFn];decide

theorem lower (p : Program) (v : Word) (k u n : Nat) :
    board p v k u (lhs p v u-1-↑n)=edge.read n := by
  let t := startTime p v
  let d := (panel p).P*(launch 0 v+u)
  let a := (-low (d+8)).toNat
  have h : ∀ i≥a,mount (panel p) 0 k (launch 0 v+u) (-↑i)=Latched.col i 0 := by
    intro i hi
    rw [settled _ _ _ _ _ (by unfold a d at hi;omega),left,
      show (- -(i:Int)).toNat=i by omega]
  have z : a=296+816*(9*Quad.Glider.Lamp.handover (d+8)+60) := by unfold a low;omega
  have b : lhs p v u-1-↑n= -↑(a+n+672*t:Nat) := by
    change low (d+8)+1-672*↑t-1-↑n=_
    unfold a low;omega
  rw [board,b,past h t _ (by omega),shifted _ _ (by omega)]
  simp only [edge,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [show a+n=296+n%816+816*(9*Quad.Glider.Lamp.handover (d+8)+60+n/816) by omega,
    repeats _ _ _ (by omega)]

theorem higher (p : Program) (v : Word) (k u : Nat) (i : Int)
    (h : rhs p v k u<i) : board p v k u i=false := by
  have g := (panel p).geometry k
  have b : (panel p).source= -2 := rfl
  unfold rhs at h
  let r := i-origin p v k u
  have e : stop p<r := by unfold r;omega
  have hi : (panel p).tap k≤r := by unfold stop at e;omega
  have z := preserved (panel p) 0 k (launch 0 v+u) (launch 0 v) r hi
  rw [Ruler.frame,Nat.zero_add,show r+offset (panel p) k (launch 0 v+u)+
      ↑((panel p).P*launch 0 v)=i by unfold r origin startTime;omega] at z
  exact z.trans (outside _ _ _ (.inr e))

def patch (p : Program) (v : Word) (k u : Nat) :=
  List.ofFn fun i : Fin (rhs p v k u+1-lhs p v u).toNat => board p v k u (lhs p v u+↑i.val)

def code (p : Program) (k u : Nat) : Encoding where
  left := edge
  right := Watched.code.right
  start v := lhs p v u
  data v := patch p v k u

theorem encoded (p : Program) (v : Word) (k u : Nat) :
    (code p k u).row v=board p v k u := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rw [←lower p v k u,show lhs p v u-1-↑(lhs p v u-i-1).toNat=i by omega]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show lhs p v u+↑(i-lhs p v u).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [higher _ _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
