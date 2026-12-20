import Rule30.HiddenFollowReturnCheck

/-!
The same site serves as the input and the output of a conditional
bit update. On an activated relay the original address is high.
The low-address comparison below is a separate diagnostic copy.
The local installation theorem accepts either address directly.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def Ready (x : Row) (j : Int) (a c : Bool) :=
  Strip x (j-47) 65 (contact a c)

def Returns (x : Row) (j : Int) (u : Bool) :=
  run x 10 (j-4)=u ∧ run x 13 (j-3)=(!u) ∧
  run x 37 (j-3)=(!u) ∧ run x 47 j=u

variable {x : Row} {j : Int} {a c : Bool} {t : Nat} {w : Data}

theorem Ready.input (h : Ready x j a c) : x j=a := by
  have z := h 47 (by decide)
  rw [show j-47+↑(47:Nat)=j by omega] at z
  exact z.trans (contactBits a c).1

theorem Ready.set (h : Ready x j a c) (b : Bool) : Ready (put x j b) j b c := by
  have z := Cascade.edit h 47 b
  have v : ∀ a b c, Cascade.change (contact a c) 47 b=contact b c := by decide +kernel
  rw [show j-47+↑(47:Nat)=j by omega,v] at z
  exact z

theorem Ready.returns (h : Ready x j a c) : Returns x j (update a c) := by
  obtain ⟨e,u,v,w,g⟩ := readings a c
  have init : Forced.On (returnPath a c 0) x (j-47) := by
    rw [e]
    exact ⟨_,List.mem_singleton_self _,h⟩
  have r := Forced.track init (returnChecks a c)
  have a₁ := Forced.read (r 10 (by decide)) u
  have a₂ := Forced.read (r 13 (by decide)) v
  have a₃ := Forced.read (r 37 (by decide)) w
  have a₄ := Forced.read (r 47 (by decide)) g
  rw [frame,show j-47+↑(33:Nat)+↑(10:Nat)=j-4 by omega] at a₁
  rw [frame,show j-47+↑(31:Nat)+↑(13:Nat)=j-3 by omega] at a₂
  rw [frame,show j-47+↑(7:Nat)+↑(37:Nat)=j-3 by omega] at a₃
  rw [frame,show j-47+↑(0:Nat)+↑(47:Nat)=j by omega] at a₄
  exact ⟨a₁,a₂,a₃,a₄⟩

theorem contactAt (h : Warm (frame x t) j w) :
    Ready (run x (t+50)) (j+↑t-15) true (w 1) := by
  have q := adequate (w 0) ⟨7,by decide⟩
  rw [show phase ((⟨7,by decide⟩ : Fin 11).val)=50 by rfl] at q
  have z := region (t:=50) h (by decide) q
  rw [←Ruler.add] at z
  obtain ⟨l,u⟩ := here (w 0) (w 1)
  have g := cone z 44 65 l
  rw [u] at g
  intro i hi
  have r := g i hi
  rw [frame,show j-156+↑(44:Nat)+↑i+↑(t+50:Nat)=j+↑t-15-47+↑i by omega] at r
  exact r

theorem recurring (w : Data) (n : Nat) :
    let z := run (row w true) (118+68*n)
    let k := (53:Int)-10*↑n
    z k=true ∧ Returns z k (w (n+1)) ∧ ∀ b, Returns (put z k b) k (update b (w (n+1))) := by
  have h := contactAt (passage w n)
  rw [show Relay.time n+50=118+68*n by unfold Relay.time;omega,
    show anchor n+↑(Relay.time n)-15=53-10*↑n by unfold anchor Relay.time;omega,
    Nat.add_comm 1 n] at h
  have r := h.returns
  rw [show update true (w (n+1))=w (n+1) by cases w (n+1) <;> rfl] at r
  exact ⟨h.input,r,fun b => (h.set b).returns⟩

end Rule30.HiddenFollow.Loop
