import Rule30.BobbinWheelBarrier

/-! A simple loading family supplies any desired three natural
populations. With unequal values the two successive operands,
the relay bank and the answer keep changing on the same run. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def preset (a b c : Nat) : Tape :=
  List.replicate a 2++(List.replicate b 1++List.replicate c 0)

theorem presetSize (a b c : Nat) : (preset a b c).length=a+b+c := by
  simp [preset,Nat.add_assoc]

theorem values (a b c : Nat) :
    let v := initial (preset a b c)
    mass v=a ∧ ahead v=b ∧ further v=c := by
  have s (d : Digit) (v : Tape) :
      mass (initial (d::v))=(decide (d=2)).toNat+mass (initial v) ∧
      ahead (initial (d::v))=(decide (d=1)).toNat+ahead (initial v) ∧
      further (initial (d::v))=(decide (d=0)).toNat+further (initial v) := by
    have g (d : Digit) :
        mass (startOf d)=(decide (d=2)).toNat ∧
        ahead (startOf d)=(decide (d=1)).toNat ∧
        further (startOf d)=(decide (d=0)).toNat := by decide +revert
    obtain ⟨x,y,z⟩ := g d
    rw [initial,List.flatMap_cons,←initial]
    simp only [mass,digits,ahead,further,List.map_append,Tally.combine] at x y z ⊢
    rw [x,y,z]
    exact ⟨rfl,rfl,rfl⟩
  dsimp only
  induction a with
  | zero =>
    induction b with
    | zero =>
      induction c with
      | zero => exact ⟨rfl,rfl,rfl⟩
      | succ c ih =>
        have e := s 0 (preset 0 0 c)
        rw [show preset 0 0 (c+1)=0::preset 0 0 c from rfl]
        rw [e.1,e.2.1,e.2.2,ih.1,ih.2.1,ih.2.2]
        simp <;> omega
    | succ b ih =>
      have e := s 1 (preset 0 b c)
      rw [show preset 0 (b+1) c=1::preset 0 b c from rfl]
      rw [e.1,e.2.1,e.2.2,ih.1,ih.2.1,ih.2.2]
      simp <;> omega
  | succ a ih =>
    have e := s 2 (preset a b c)
    rw [show preset (a+1) b c=2::preset a b c from rfl]
    rw [e.1,e.2.1,e.2.2,ih.1,ih.2.1,ih.2.2]
    simp <;> omega

theorem across (a b c r : Nat) :
    let v := preset a b c
    mass (state v (3*r))=a ∧ mass (state v (3*r+1))=b ∧
    mass (state v (3*r+2))=c ∧ mass (state v (3*r+3))=a := by
  obtain ⟨u,w,y⟩ := values a b c
  dsimp only [state]
  rw [(cycle _ (3*r)).2.2,Nat.add_comm (3*r) 1,Nat.add_comm (3*r) 2,period,period,
    (cycle _ 0).1,(cycle _ 0).2.1]
  have t := period (initial (preset a b c)) 0 r
  rw [Nat.zero_add] at t
  rw [t]
  exact ⟨u,w,y,u⟩

theorem balance (v : Tape) (n : Nat) :
    mass (state v (n+1))+mass (state v n)+mass (state v (n+2))=v.length := by
  rw [Nat.add_comm (mass _),state,state,state,complete,(fixedSize _).2.2]

theorem expands (v : Tape) (r : Nat) : (state v (3*r)).length=3*v.length+r*v.length := by
  have p := many (initial v) 0 r
  rw [Nat.zero_add,rotate,(fixedSize _).2.1,(fixedSize _).2.2] at p
  exact p


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
