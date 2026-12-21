import Rule30.TrackSpoolSpindlePortalShadeLatchRotorOdd

/-!
Repeated conditional complements on a period-four western background.
At each turn a control and a data bit recur as literal cells, and
the control selects the next data update indefinitely.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 5400
set_option maxHeartbeats 4000000

namespace Shade.Latch.Rotor.Odd
variable {x : Tape} {n : Nat} {a b : Bool}

def ring (v : Nat) (j : Nat) := v.testBit (j%4)
def wall := ring 14

theorem shifted : drop wall 6=ring 11 := by
  funext j
  have u : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases u with h|h|h|h <;> simp [drop,wall,ring,Nat.add_mod,h] <;> rfl

theorem propagate (v w : Nat) (q : Carry)
    (e : ∀j : Fin 6,fill q (ring v) j.val=ring w j.val) :
    fill q (ring v)=ring w := by
  funext j
  match j with
  | 0 => exact e 0
  | 1 => exact e 1
  | j+2 =>
    have f := e ⟨j%4+2,by omega⟩
    simp only [fill,push,ring] at f ⊢
    simpa only [show (j%4+2)%4=(j+2)%4 by omega,show (j%4+1)%4=(j+1)%4 by omega,
      Nat.mod_mod] using f

theorem loaded : wall=flip wall := by
  have h : fillTrace (digits "2120").reverse (drop wall 6)=wall := by
    change fill cold (fill hot (fill warm (fill hot (drop wall 6))))=_
    rw [shifted,propagate 11 4 hot (by decide),propagate 4 13 warm (by decide),
      propagate 13 2 hot (by decide),propagate 2 14 cold (by decide)]
    rfl
  have p := Repeat.unpacked (digits "2120").reverse (drop wall 6)
  rw [h] at p
  rw [flip,plate,p]
  funext j
  rw [Rec.concat]
  split
  · have t : ∀i : Fin 6,wall i.val=(46:Nat).testBit i.val := by decide
    exact t ⟨j,by assumption⟩
  rw [drop,Nat.add_sub_of_le (by omega : 6≤j)]

def data (a b : Bool) : Nat → Bool
  | 0 => a
  | k+1 => data a b k ^^ !b

theorem value (a b : Bool) (k : Nat) :
    data a b (2*k)=a ∧ data a b (2*k+1)=(a ^^ !b) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by rfl,data,ih.2,data,data,ih.2]
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem endless (l : 2≤n) (e : drop x n=join (pair a b) wall) (k : Nat) :
    drop (steps x (4*k)) (n+6*k)=join (pair (data a b k) b) wall := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [loaded] at ih
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,data]
    exact toggle (by omega) ih

theorem pinsAt (l : 2≤n) (e : drop x n=join (pair a b) wall) (k : Nat) :
    let p : Int := -↑n-2*↑k
    Rule30.run (RingScan.row x) (4*k) p=data a b k ∧
    Rule30.run (RingScan.row x) (4*k) (p-4)=b := by
  have h := (Stage.unpack (endless l e k)).1
  have u := h 0 (by decide)
  have v := h 4 (by decide)
  rw [show ∀r s,(word (pair r s)).testBit 0=r by intro r s;cases r <;> cases s <;> rfl,
    ←run_eq,atTime,Cascade.frame] at u
  rw [show ∀r s,(word (pair r s)).testBit 4=s by intro r s;cases r <;> cases s <;> rfl,
    ←run_eq,atTime,Cascade.frame] at v
  dsimp only
  rw [show -↑n-2*(↑k:Int)=0+↑(4*k:Nat)-↑(n+6*k+0:Nat) by omega,
    show (0:Int)+↑(4*k:Nat)-↑(n+6*k+0:Nat)-4=0+↑(4*k:Nat)-↑(n+6*k+4:Nat) by omega]
  exact ⟨u,v⟩

end Shade.Latch.Rotor.Odd
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
