import Rule30.HiddenFollowCountdownFixed

/-!
A dormant stored bit on a 34-command section. Both encodings pass
an incoming base pulse at the same phase and delay. Clear one cell
of a stored one to emit a pulse from inside the section. No eastern
continuation is prescribed, even for this new launch.
-/
namespace Rule30.HiddenFollow.Phase.Seek
open HiddenTile
open Bridge (Arrival)
open Ruler (frame)
open Packet (Has evolve)

def prefixBits := List.replicate 17 false ++ [true,false,true,true,true,true]
def suffixBits := [false,false,false,false,true,false,true,true]
def program (b : Bool) := prefixBits ++ b::(!b)::false::suffixBits

def segment (b : Bool) := 2^837*slot b 31+body false 57
def trigger := Cascade.change (segment true) 1162 false
def Stored (x : Row) (j : Int) (b : Bool) := Cold x (j+31671) 4 (program b)
def pin (j : Int) := j+8929

set_option exponentiation.threshold 3000
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem equal (b : Bool) : distance (program b)=31671 ∧ (program b).length=34 ∧
    finish .base (program b)=.base ∧ elapsed .base (program b)=23868 := by
  cases b <;> decide +kernel

theorem tail : distance suffixBits=7767 ∧ suffixBits.length=8 ∧
    finish .low suffixBits=.base ∧ elapsed .low suffixBits=5832 := by decide +kernel

theorem pin_value (b : Bool) : (segment b).testBit 1162=b := by cases b <;> decide +kernel

theorem active : clear 900 2 trigger=true ∧
    evolve trigger 900%2^State.low.width=State.low.code := by decide +kernel

variable {x y : Row} {j : Int} {b : Bool} {t : Nat}

theorem Stored.middle (h : Stored x j b) :
    Strip x (j+7767) 2868 (segment b) ∧ Cold x (j+7767) 2 suffixBits := by
  have e : Cold x (j+31671) 4 (prefixBits ++ b::(!b)::false::suffixBits) := h
  have z := e.skip
  rw [show distance prefixBits=21036 by rfl,show prefixBits.length=23 by rfl,
    show j+31671-↑(21036:Nat)=j+10635 by omega] at z
  have m := (z.rephase (q:=31) (by decide)).slot
  obtain ⟨u,v⟩ := m
  rw [Cold] at v
  have w := Pace.join v.1 u (parts false 57).1
  rw [show j+10635-2031-↑(span false)=j+7767 by rw [show span false=837 by rfl];omega] at w v
  exact ⟨w,v.2.rephase (by decide)⟩

theorem Stored.read (h : Stored x j b) : x (pin j)=b := by
  have e := h.middle.1 1162 (by decide)
  rwa [show j+7767+↑(1162:Nat)=pin j by unfold pin;omega,pin_value] at e

theorem start (h : Strip x j 2868 trigger) : Arrival x j 2 State.low 900 := by
  have u : Has x j 2868 trigger := fun i l => (h i l).symm
  refine ⟨?_,?_,by decide⟩
  · intro t k
    refine ⟨evolve trigger t,?_,cleared active.1 k⟩
    intro i z
    rw [frame,show j+↑i+↑t=j+↑t+↑i by omega]
    exact (u.after (m:=2) t (by omega) i z).symm
  intro i k
  have z := u.after (m:=State.low.width) 900 (by decide) i k
  rw [frame,show j+↑i+↑(900:Nat)=j+↑(900:Nat)+↑i by omega,←z,←active.2,
    Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and]

theorem window {p : Nat} {v : List Bool} (f : Cold x j p v)
    (r : ∀i,j-↑(distance v)≤i → i<j → x i=y i) : Cold y j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons c v ih =>
    rw [Cold] at f ⊢
    rw [distance] at r
    refine ⟨fun i l => ?_,ih f.2 (fun i a b => r i (by omega) (by omega))⟩
    rw [←r _ (by omega) (by omega)]
    exact f.1 i l

theorem Stored.launch (h : Stored x j true) (e : ∀i,j≤i → i<j+31671 →
    y i=if i=pin j then false else x i) : Arrival y j 4 State.base 6732 := by
  have u : Strip y (j+7767) 2868 trigger := by
    intro i l
    rw [e _ (by omega) (by omega),trigger,Cascade.change_bit,h.middle.1 i l]
    congr 1
    exact propext (by unfold pin;omega)
  have w : Cold y (j+7767) 2 suffixBits := by
    refine window h.middle.2 (fun i l d => ?_)
    rw [tail.1] at l
    rw [e _ (by omega) (by omega),if_neg (by unfold pin;omega)]
  have g := (start u).go w
  rw [tail.1,tail.2.1,tail.2.2.1,tail.2.2.2,show j+7767-↑(7767:Nat)=j by omega] at g
  exact ⟨fun i l => (g.1 i l).rephase (by omega),g.2.1,by decide⟩

theorem Stored.pass (h : Stored x j b) (a : Arrival x (j+31671) 4 State.base t) :
    Arrival x j 4 State.base (t+23868) := by
  have u := a.go h
  obtain ⟨w,l,d,c⟩ := equal b
  rw [w,l,d,c,show j+31671-↑(31671:Nat)=j by omega] at u
  exact ⟨fun i e => (u.1 i e).rephase (by omega),u.2.1,by have := u.2.2;omega⟩

end Rule30.HiddenFollow.Phase.Seek
