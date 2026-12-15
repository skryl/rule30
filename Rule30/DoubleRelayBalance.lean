import Rule30.DoubleRelayContactResult
import Rule30.TideUndo

/-!
An alternating western exterior, with a two-word head whose backwards
speed is exactly three rays per tick. The ten-cell signature closes
under both unknown eastern boundary bits. This gives a concrete
unbounded counter and excludes every nontrivial phase return.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Packet Plan.Packed

def tag (q : Bool) := 0xf1+128*q.toNat
def child (q u v : Bool) := !q && (u || v)

structure Front (x : Row) (b : Int) : Prop where
  west : ∀ j<b, x j=decide ((b-j)%2=1)
  head : ∃ q, Has x b 10 (tag q)

variable {x y : Row} {b : Int}

theorem Front.one (h : Front x b) : x b=true := by
  obtain ⟨q,p⟩ := h.head
  have e := p 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at e
  rw [←e];cases q <;> rfl

theorem Front.extend (h : Front x b) :
    ∃ q, Has x (b-3) 13 (join 1 3 5 (tag q)) := by
  obtain ⟨q,p⟩ := h.head
  have w : Has x (b-3) 3 5 := by
    intro i hi
    rw [h.west _ (by omega)]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [decide_eq_true (by omega)];rfl
    · rw [decide_eq_false (by omega)];rfl
    rw [decide_eq_true (by omega)];rfl
  refine ⟨q,w.append (m:=10) (b:=tag q) ?_⟩
  rw [show b-3+↑(3:Nat)=b by omega]
  exact p

set_option maxHeartbeats 1800000 in
private theorem checked (q u v : Bool) (i : Fin 10) :
    (Tide.peel (fun j => (join 1 3 5 (tag q)).testBit (i.val+j))
      (u,v) (13-i.val)).1=(tag (child q u v)).testBit i.val := by
  decide +revert +kernel

private theorem pull (a : Int) (q : Bool)
    (h : Has (frame y 1) a 13 (join 1 3 5 (tag q))) :
    ∃ w, Has y a 10 (tag w) := by
  refine ⟨child q (y (a+13)) (y (a+14)),?_⟩
  intro i hi
  have g := Tide.exactPeel y (a+i) (13-i)
  rw [show a+↑i+↑(13-i:Nat)=a+13 by omega,show a+13+1=a+14 by omega] at g
  have t := Tide.samePeel (v:=fun j => (join 1 3 5 (tag q)).testBit (i+j))
      (w:=Tide.ahead (Rule30.step y) (a+i)) (n:=13-i) (y (a+13),y (a+14)) (by
    intro j hj
    dsimp only
    rw [h (i+j) (by omega),Tide.ahead,frame,show a+↑(i+j:Nat)+↑(1:Nat)=a+i+1+j by omega]
    rfl)
  exact (checked q _ _ ⟨i,hi⟩).symm.trans (congrArg Prod.fst (t.trans g))

private theorem low (a : Int) (h : ∀ j<a, frame y 1 j=decide ((a-j)%2=0))
    (s : y a=true) : ∀ j<a, y j=decide ((a-j)%2=1) := by
  have f (i : Nat) : y (a-1-i)=decide (i%2=0) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      let j := a-1-i
      have p : y (j+1)=true ∨ y (j+2)=true := by
        by_cases e : i=0
        · left;rw [show j+1=a by unfold j;omega,s]
        by_cases u : i%2=1
        · left;rw [show j+1=a-1-↑(i-1:Nat) by unfold j;omega,ih (i-1) (by omega),
            decide_eq_true (by omega)]
        right;rw [show j+2=a-1-↑(i-2:Nat) by unfold j;omega,ih (i-2) (by omega),
          decide_eq_true (by omega)]
      have g := h j (by unfold j;omega)
      change localRule (y (j+1-1)) (y (j+1)) (y (j+1+1))=_ at g
      rw [Int.add_sub_cancel,show j+1+1=j+2 by omega,localRule,
        (show (y (j+1) || y (j+2))=true by simpa using p),Bool.xor_true] at g
      change y j=_
      rw [←Bool.not_not (y j),g]
      by_cases e : i%2=0
      · rw [decide_eq_true e,decide_eq_false (by unfold j;omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by unfold j;omega)];rfl
  intro j hj
  have e := f (a-1-j).toNat
  rw [show a-1-↑(a-1-j).toNat=j by omega] at e
  rw [e]
  simp only [show (a-1-j).toNat%2=0 ↔ (a-j)%2=1 by omega]

theorem Front.backward (h : Front (frame y 1) b) : Front y (b-3) := by
  obtain ⟨q,w⟩ := h.extend
  obtain ⟨p,v⟩ := pull _ q w
  refine ⟨low _ ?_ ?_,p,v⟩
  · intro j hj
    rw [h.west _ (by omega)]
    simp only [show (b-j)%2=1 ↔ (b-3-j)%2=0 by omega]
  have z := v 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  rw [←z];cases p <;> rfl

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
