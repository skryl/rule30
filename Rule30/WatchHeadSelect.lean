import Rule30.WatchHeadDispatch
import Rule30.SwitchGate

/-!
One physical selector, two uses. Applied locally it chooses either
adjacent data bit by their central control, and complements it.
After a scan, an arbitrary remote control block specifies the operation.
-/
namespace Rule30.HeadDispatch
open Ruler (frame add)
open Packet (Has evolve)
open Plan.Packed (join)

def choose (a b c : Bool) := if b then !a else !c

private theorem local_table : ∀ u : Fin (2^6),
    let w := evolve (join 1 6 35 u.val) 5
    w.testBit 0=choose (u.val.testBit 0) (u.val.testBit 1) (u.val.testBit 2) ∧
    (w.testBit 0=false → w.testBit 1=true) := by
  decide +kernel

variable {x : Row} {j : Int}

theorem Header.fire (h : Header x j) :
    frame x 5 (j-6)=choose (x j) (x (j+1)) (x (j+2)) ∧
    (frame x 5 (j-6)=false → frame x 5 (j-5)=true) := by
  obtain ⟨u,a⟩ := Switch.packed x j 6
  have k : Has x (j-6+↑(6:Nat)) 6 u.val := by
    rwa [show j-6+↑(6:Nat)=j by omega]
  have b := (Has.append h k).after 5 (m:=2) (by decide)
  have v := local_table u
  dsimp only at v
  rw [b _ (by decide),b _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),
    show j-6+↑(5:Nat)+↑(0:Nat)=j-6+↑(5:Nat) by omega,
    show j-6+↑(5:Nat)+↑(1:Nat)=j-5+↑(5:Nat) by omega,
    show j+↑(0:Nat)=j by omega,Int.natCast_one,show j+↑(2:Nat)=j+2 by omega] at v
  exact v

theorem remote (h : Header x j) (m : Nat) (pos : 0<m)
    (g : Gap x j (8*m)) :
    let r := j+16*↑m
    let y := frame x (8*m+5)
    y (j-6)=select (x j) (x r) (x (r+1)) (x (r+2)) ∧
      (y (j-6)=false → y (j-5)=true) := by
  obtain ⟨a,b,c,_⟩ := arrival (by omega) g
  rw [show j+2*↑(8*m:Nat)=j+16*↑m by omega] at a b c
  have f := (h.wait m g).fire
  dsimp only
  rw [add]
  refine ⟨f.1.trans ?_,f.2⟩
  rw [a,b]
  cases u : x (j+16*↑m)
  · cases v : x (j+16*↑m+1)
    · rw [c u v];rfl
    simp [select,choose]
  simp [select,choose]

/-- Place two independent data bits at j and j+16m+2. A raw bit at
j+16m routes one of them into the output. A zero spacer is needed only
on the far branch. The last marker is only for detecting arrival. -/
theorem dispatch (h : Header x j) (m : Nat) (pos : 0<m)
    (g : Gap x j (8*m)) (mark : x (j+16*↑m+3)=true)
    (guard : x (j+16*↑m)=false → x (j+16*↑m+1)=false) :
    Signal (frame x (8*m)) j ∧
    (∀ t<8*m, ¬Signal (frame x t) j) ∧
    frame x (8*m+5) (j-6)=
      (if x (j+16*↑m) then x j else !x (j+16*↑m+2)) := by
  obtain ⟨a,b⟩ := first h m pos g (.inr (.inr (.inr mark)))
  refine ⟨a,b,(remote h m pos g).1.trans ?_⟩
  cases e : x (j+16*↑m)
  · simp [select,guard e]
  rfl

/-- Coding the command as a pair of output values implements every
unary function. Both values can be chosen independently of the bit. -/
theorem table (a lo hi : Bool) :
    select a ((!lo) && hi) (lo && !hi) (!lo && !hi)=(if a then hi else lo) := by
  decide +revert +kernel

theorem programmed (h : Header x j) (m : Nat) (pos : 0<m) (lo hi : Bool)
    (g : Gap x j (8*m))
    (b : x (j+16*↑m)=(!lo && hi))
    (c : x (j+16*↑m+1)=(lo && !hi))
    (d : x (j+16*↑m+2)=(!lo && !hi))
    (mark : x (j+16*↑m+3)=true) :
    Signal (frame x (8*m)) j ∧
    (∀ t<8*m, ¬Signal (frame x t) j) ∧
    frame x (8*m+5) (j-6)=(if x j then hi else lo) := by
  obtain ⟨u,v⟩ := first h m pos g (.inr (.inr (.inr mark)))
  exact ⟨u,v,by rw [(remote h m pos g).1,b,c,d,table]⟩

end Rule30.HeadDispatch
