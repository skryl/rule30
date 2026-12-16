import Rule30.PentaSpliceTrace
import Rule30.FlarePinVeto

/-! A fixed exit from a packet register to a Flare Pin. The western
plate is prepared once, using the zero packet and a 15-tick repair.
It works for both register states, without any further contact and
with arbitrary eastern continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta.Splice
open Two.Feedback Two.Feedback.Control
open Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096

def reference : Row := fun j =>
  if j<0 then (Five.code false).testBit (j+19).toNat else
    (packet (state false)).testBit j.toNat

def exitRow := Pin.install reference 15 (-4)

theorem referenceReady : Held exitRow exitRow (state false) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro i l
  rw [exitRow,Pin.install,if_neg (by omega),reference,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega]

variable {x : Row} {d : Bool}

private theorem low (h : Held x exitRow (state d)) :
    let y := run x 13
    y (-6)=false ∧ y (-5)=true ∧ y (-4)=d ∧ y (-3)=d ∧ y (-2)=(!d) := by
  have z : Has x (-19) 19 (Five.code false) := by
    intro i l
    rw [h.base _ (by omega),exitRow,Pin.install,if_neg (by omega),reference,if_pos (by omega),
        show ((-19:Int)+↑i+19).toNat=i by omega]
  obtain ⟨u,_,p,_⟩ := certified false d
  have f := Stride.sound (z.append (m:=8) (b:=packet (state d)) h.data) p
  rw [u] at f
  have g : 5≤n false d := by cases d <;> decide
  have v (i : Nat) (e : i<5) :
      run x 13 (-6+i)=(born false d).testBit i := (f i (by omega)).symm
  change run x 13 (-6+↑(0:Nat))=false ∧ run x 13 (-6+↑(1:Nat))=true ∧
    run x 13 (-6+↑(2:Nat))=d ∧ run x 13 (-6+↑(3:Nat))=d ∧ run x 13 (-6+↑(4:Nat))=(!d)
  rw [v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  cases d <;> decide +kernel

private theorem late (h : Held x exitRow (state d)) :
    run x 14 (-5)=true ∧ run x 15 (-4)=d := by
  obtain ⟨a,b,c,e,f⟩ := low h
  have g : run x 14 (-5)=true := by
    change localRule (run x 13 (-6)) (run x 13 (-5)) (run x 13 (-4))=_
    rw [a,b,c];cases d <;> rfl
  refine ⟨g,?_⟩
  change localRule (run x 14 (-5))
    (localRule (run x 13 (-5)) (run x 13 (-4)) (run x 13 (-3)))
    (localRule (run x 13 (-4)) (run x 13 (-3)) (run x 13 (-2)))=_
  rw [g,b,c,e,f];cases d <;> rfl

private theorem matchLow (h : Held x exitRow (state d)) (j : Int) (l : j< -4) :
    run x 15 j=run exitRow 15 j := by
  have p (i : Int) (e : i<7) : x i=exitRow i := by
    by_cases g : i<0
    · exact h.base i g
    have f : (packet (state d)).testBit i.toNat=(packet (state false)).testBit i.toNat :=
      (show ∀a : Fin 7,(packet (state d)).testBit a.val=
        (packet (state false)).testBit a.val by cases d <;> decide) ⟨i.toNat,by omega⟩
    rw [show i=0+↑i.toNat by omega,←h.data _ (by omega),←referenceReady.data _ (by omega),f]
  have s (i : Int) (e : i< -4) : run x 13 i=run exitRow 13 i := by
    by_cases w : i< -6
    · apply light_cone
      exact fun a _ b => p a (by omega)
    rcases (show i= -6 ∨ i= -5 by omega) with rfl|rfl
    · exact (low h).1.trans (low referenceReady).1.symm
    exact (low h).2.1.trans (low referenceReady).2.1.symm
  have v (i : Int) (e : i< -4) : run x 14 i=run exitRow 14 i := by
    by_cases w : i= -5
    · subst i; exact (late h).1.trans (late referenceReady).1.symm
    change Rule30.step (run x 13) i=Rule30.step (run exitRow 13) i
    rw [Rule30.step,Rule30.step,s _ (by omega),s _ (by omega),s _ (by omega)]
  by_cases w : j= -5
  · subst j
    change Rule30.step (run x 14) (-5)=Rule30.step (run exitRow 14) (-5)
    rw [Rule30.step,Rule30.step,v _ (by omega),localRule,localRule,
      (late h).1,(late referenceReady).1,Bool.true_or,Bool.true_or]
  change Rule30.step (run x 14) j=Rule30.step (run exitRow 14) j
  rw [Rule30.step,Rule30.step,v _ (by omega),v _ (by omega),v _ (by omega)]

theorem terminal (h : Held x exitRow (state d)) :
    (∀j< -4,run x 15 j=Pin.template (-4) j) ∧ run x 15 (-4)=d :=
  ⟨fun _ l => (matchLow h _ l).trans (Pin.priorAt _ _ _ _ l),(late h).2⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
