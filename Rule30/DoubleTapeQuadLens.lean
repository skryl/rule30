import Rule30.DoubleTapeQuadWatchRead
import Rule30.DoubleTapeQuadReport

/-!
Three local obstructions to periodic stock. The identity table
has a seven-cell forbidden word in its raw lower strip. The fresh
collision and the released right-going lane each have a short
forbidden word of their own.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Lens
open Ruler Routing.Op Two.Feedback Control Watch
set_option Elab.async false

def sensor := Watch.alarm id
def Stripe (x : Row) (j : Int) (n : Nat) :=
  ∃ a : Int,∀ i<n,x (j+i)=bit (a+i)

variable {x y : Row} {q : State} {j : Int} {t n a d : Nat}

theorem reject (h : Fits x j n a)
    (absent : ∀ u : Fin 101,¬∀ i : Fin n,a.testBit i.val=bit (u.val+i.val)) :
    ¬Stripe x j n := by
  rintro ⟨p,f⟩
  apply absent ⟨(p%101).toNat,by omega⟩
  intro i
  rw [←h i.val i.2,f _ i.2]
  apply bit.same
  dsimp only
  omega

private def keys := exitCodes++(table id).route.tape++commands

private def code := 260532655948898317751679270388312629163900645920305409618604029215830485350550042048237407788434003188125384382959715978294560122896229488497705463724788924077900938237849859801607429936478675078134758393797138687780006747172179375946368995768337216399

private theorem valid : keys.all Dense.safe=true := by
  rw [keys,List.all_append,List.all_append,exit_safe,(table id).route.safe,Quad.safe];rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem correct : Seal.check keys code=true := by decide +kernel

private theorem loaded (h : Down x ((table id).make y)) :
    Fits x (-838) 836 code := by
  have a : Down x (Dense.load keys (fill 195 y)) := by
    rw [keys,Five.Device.tape_append,Five.Device.tape_append]
    exact h
  exact Seal.fixed a valid correct rfl

theorem unusual (h : sensor.fires x) : ¬Stripe x (-838) 7 := by
  obtain ⟨z,d,_,e⟩ := (Watch.fires.mp h).complete
  have f := loaded d
  have w : Fits x (-838) 7 15 := by
    intro i hi
    rw [e _ (by omega),f _ (by omega)]
    exact (show ∀ k : Fin 7,code.testBit k.val=(15:Nat).testBit k.val by
      decide +kernel) ⟨i,hi⟩
  exact reject w (by decide +kernel)

theorem signal (h : Impact d x y q) (lo : 195≤d) :
    Fits (shield d x) (-75) 8 175 := by
  have v (s : State) : 4≤length s ∧
      ∀ k : Fin 4,(expanded s).testBit k.val=(175:Nat).testBit (4+k.val) := by
    decide +revert +kernel
  intro i hi
  by_cases e : i<4
  · rw [h.low _ (by omega)]
    exact (show ∀ k : Fin 4,stock 0 (-75+k.val)=(175:Nat).testBit k.val by
      decide +kernel) ⟨i,e⟩
  rw [shield,if_neg (by unfold cells;omega),
    show (-75:Int)+↑i= -71+↑(i-4:Nat) by omega,h.2 _ (by have := (v q).1;omega),
    (v q).2 ⟨i-4,by omega⟩]
  dsimp only
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt e)]

theorem head (h : Lane .right x t j) : Fits x (j-4) 9 282 := by
  have a : (95+j+11*t)%101=90 := h.1
  intro i hi
  by_cases e : i<4
  · rw [h.early _ (by omega),stock,bit.same (j:=86+i) (by omega)]
    exact (show ∀ k : Fin 4,bit (86+k.val)=(282:Nat).testBit k.val by
      decide +kernel) ⟨i,e⟩
  rw [show j-4+↑i=j+↑(i-4:Nat) by omega,h.2.1.1 _ (by change _<5;omega)]
  exact (show ∀ k : Fin 9,4≤k.val →
    (17:Nat).testBit (k.val-4)=(282:Nat).testBit k.val by decide +kernel) ⟨i,hi⟩ (Nat.le_of_not_gt e)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Lens
