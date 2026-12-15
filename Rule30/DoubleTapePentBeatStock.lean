import Rule30.DoubleTapePentBeatCode

/-! The probe lies strictly west of every mature returning lane.
The expanding signal can reach it earlier for exactly one sample. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

variable {x y : Row} {z t n : Nat} {p j : Int} {e : Bool} {q : State}

private theorem marker (a : Lane .right x z p) : Fits x (p-7) 12 2260 := by
  have align : (95+p+11*z)%101=90 := a.1
  intro i hi
  by_cases l : i<7
  · rw [a.early _ (by omega),stock,bit.same (j:=83+i) (by omega)]
    exact (show ∀ k : Fin 7,bit (83+k.val)=(2260:Nat).testBit k.val by
      decide +kernel) ⟨i,l⟩
  rw [show p-7+↑i=p+↑(i-7:Nat) by omega,a.2.1.1 _ (by change _<5;omega)]
  exact (show ∀ k : Fin 12,7≤k.val →
    (17:Nat).testBit (k.val-7)=(2260:Nat).testBit k.val by decide +kernel) ⟨i,hi⟩ (by dsimp;omega)

private theorem match7 (u i : Fin 7) (hi : i.val+u.val<7) :
    i.val<Quick.clear 2260 12 u.val ∧
    (evolve 2260 u.val).testBit i.val=bit (83+i.val+11*u.val) := by
  decide +revert +kernel

theorem outside (a : Lane .right x z p) (l : t<10) (g : j+↑t<p) :
    frame x t j=stock (z+t) j := by
  by_cases low : j<p-7
  · exact (a.right 1).2 t l j (by omega)
  let i := (j-(p-7)).toNat
  have f : j=p-7+(i:Int) := by dsimp [i];omega
  obtain ⟨b,c⟩ := match7 ⟨t,by omega⟩ ⟨i,by omega⟩ (by dsimp;omega)
  have h : (95+p+11*z)%101=90 := a.1
  rw [f,Quick.reveal (marker a) _ _ b,c,stock]
  apply bit.same
  dsimp only
  omega

theorem stays (a : Lane .right x z p) (g : j+↑t<p) : frame x t j=stock (z+t) j := by
  let k := t/10
  let u := t%10
  have h : t=10*k+u := by dsimp [k,u];omega
  rw [h,Ruler.add,←Nat.add_assoc]
  exact outside (a.right k).1 (by dsimp [u];omega) (by omega)

def line (e : Bool) : Int := -535+drift e
def plain (e : Bool) (t : Nat) := stock t (line e-t)
def pulse (e : Bool) (q : State) (t : Nat) :=
  if e=true ∧ q=0 ∧ t=135 then true else plain e t

private def lowWord := 65093194421734441668194573048123324871282904549841500348827
private def seed (q : State) := (lowWord ||| (110 <<< 199)) ||| (expanded q <<< 206)

private theorem opened (a : Impact (drift e) x y q) :
    Fits (Quad.shield (drift e) x) (-260) (206+length q) (seed q) := by
  have b : Fits (Quad.shield (drift e) x) (-260) 199 lowWord := by
    intro i hi
    rw [a.low _ (by omega)]
    exact (show ∀ k : Fin 199,stock 0 (-260+k.val)=lowWord.testBit k.val by
      decide +kernel) ⟨i,hi⟩
  have c : Fits (Quad.shield (drift e) x) (-61) 7 110 := by
    intro i hi
    rw [Quad.shield,if_neg (by unfold Quad.cells;omega),a.1 _ (by omega),fill,
      if_neg (by omega),show (-61+↑i+54+7:Int).toNat=i by omega]
  have d : Fits (Quad.shield (drift e) x) (-54) (length q) (expanded q) := by
    intro i hi
    rw [Quad.shield,if_neg (by unfold Quad.cells;omega),a.2 i hi]
  exact (b.join c (by decide)).join d (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
private theorem checked (e : Bool) (q : State) (i : Fin 158) (lt : i.val<wait q) :
    let j := (260+line e-i.val).toNat
    j<Quick.clear (seed q) (206+length q) i.val ∧
    (evolve (seed q) i.val).testBit j=pulse e q i.val := by
  decide +revert +kernel

private theorem placement (e : Bool) (q : State) :
    56≤wait q ∧ wait q≤158 ∧ line e < -810+(place q:Int)+wait q ∧ line e≥ -101 :=
  by decide +revert +kernel

theorem middle (a : Impact (drift e) x y q) (l : t+533≤Quad.time (drift e)) :
    frame x t (line e-t)=pulse e q t := by
  obtain ⟨_,v,m,u⟩ := placement e q
  rw [Quad.high (drift e) _ _ _ (by unfold line;unfold Quad.time at l;unfold Quad.cells;omega)]
  by_cases b : t<wait q
  · obtain ⟨h,g⟩ := checked e q ⟨t,by omega⟩ b
    have c := Quick.reveal (opened a) _ _ h
    dsimp only at c g
    rw [show (-260:Int)+↑(260+line e-t).toNat=line e-t by omega] at c
    exact c.trans g
  have f : ¬(e=true ∧ q=0 ∧ t=135) := by
    rintro ⟨_,rfl,rfl⟩;exact b (by decide)
  have c := stays (t:=t-wait q) (j:=line e-t) a.lane (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at c
  rw [pulse,if_neg f]
  exact c

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
