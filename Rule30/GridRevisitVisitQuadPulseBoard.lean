import Rule30.GridRevisitVisitQuadPulseBoot

/-!
One finite row clocks a four-bit register, changes a physical operand on its last operation, combines it with a separate marker and returns a new field marker. Enlarging the unary count leaves the western program unchanged.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse
open Three (western)
open Ruler (frame)
open Arithmetic (Agree)

variable {a s : Tape} {k j d w r : Nat} {h b c f : Bool}

theorem turns (k j : Nat) (l : 42≤k) : ∃u,rounds k j=32*u+2 := by
  obtain ⟨q,y⟩ := Nat.exists_eq_add_of_le (show 5≤k by omega)
  refine ⟨2^q*(3*j),?_⟩
  rw [rounds,lane,y,Nat.pow_add,Nat.mul_assoc,Nat.add_comm]

theorem stored (b c : Bool) (k j : Nat) (l : 42≤k) :
    State (frame (source b c) (98304*(rounds k j-1))) 1 (!b,c) (false,true) ∧
    State (frame (source b c) (98304*rounds k j)) 2 (b,c) (true,false) := by
  obtain ⟨u,g⟩ := turns k j l
  rw [g,show 98304*(32*u+2-1)=3145728*u+98304 by omega,
    show 98304*(32*u+2)=3145728*u+98304*2 by omega,Ruler.add,Ruler.add]
  exact advances ((initial b c).rounds u)

theorem generated (g : Role a b c) (l : 42≤k) (j : Nat) (h : Bool) :
    let x := deck k j a h
    let n := port k j
    let m := rounds k j
    steps x (date (m-1)) (n+38)=(!b) ∧ steps x (date m) (n+38)=b ∧
    Contact (steps x (contactDate m)) n h b c true false := by
  have z := stored b c k j l
  have h₀ := all g l j h (i:=rounds k j-1) (by omega)
  have h₁ := all g l j h (i:=rounds k j) (by omega)
  have v := contact (launch k j a h).1 (initial b c).pair.clock.east
    (fun r p => (inputFixed _ _ _ _ r (by omega)).trans (prepared g r p)) z.2
  exact ⟨(h₀ 38 (by decide)).trans (congrArg Prod.fst z.1.pair.data),
    (h₁ 38 (by decide)).trans (congrArg Prod.fst z.2.pair.data),v⟩

theorem joint (q : Receiver a h d w f s) (g : Role a b c) (l : 42≤w+r) (j : Nat) :
    let x := deck (w+r) j a h
    let n := port (w+r) j
    let m := rounds (w+r) j
    let t := contactDate m
    let v := location t n
    steps x (date (m-1)) (n+38)=(!b) ∧ steps x (date m) (n+38)=b ∧
    Rule30.run (row x) t v=(!h) ∧
    Rule30.run (row x) (t+1) (v-1)=writeC h b c ∧
    Rule30.run (row x) (t+2) (v-2)=writeE h b c true false ∧
    Running (steps x (date m+d)) (n+w) 0 f ∧
    Agree r (drop (steps x (date m+d)) (n+w)) s := by
  obtain ⟨u,p,v⟩ := generated g l j h
  obtain ⟨y,z,t⟩ := observe v
  exact ⟨u,p,y,z,t,released q r j⟩

theorem andRole (b : Bool) (s : Tape) : Role (Route.board b s) b false := by
  have w : Window (Route.board b s) 0 72 (Route.header b).testBit := by
    intro r l
    rw [Nat.zero_add];exact if_pos l
  have e := Route.front w
  rw [Hidden.zero] at e
  exact e

theorem transfer (r j : Nat) (b h : Bool) (s : Tape) :
    let x := deck (190+r) j (Route.board b s) h
    let n := port (190+r) j
    let m := rounds (190+r) j
    let t := contactDate m
    let v := location t n
    steps x (date (m-1)) (n+38)=(!b) ∧ steps x (date m) (n+38)=b ∧
    Rule30.run (row x) t v=(!h) ∧
    Rule30.run (row x) (t+1) (v-1)=(h && b) ∧
    Rule30.run (row x) (t+2) (v-2)=(!(h && b)) ∧
    Running (steps x (date m+142)) (n+190) 0 (h && b) ∧
    Agree r (drop (steps x (date m+142)) (n+190)) s := by
  simpa only [writeC,writeE,Bool.false_xor,if_true] using
    joint (r:=r) (andGate h b s) (andRole b s) (by omega) j

end Quad.Pulse

end Rule30.Grid.Revisit.Visit
