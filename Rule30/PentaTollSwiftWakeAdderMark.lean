import Rule30.PentaTollSwiftWakeAdderPhase

/-!
A seven-cell spatial marker. In increasing site order the three
words are 1101110, 1001001 and 1111111. These checks use a single
row. Neither the inputs nor the delay enter the marker test.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier ZeroReturn.GrowingGate
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def code (f : Fin 7 → Bool) := 64*(f 0).toNat+32*(f 1).toNat+16*(f 2).toNat+
  8*(f 3).toNat+4*(f 4).toNat+2*(f 5).toNat+(f 6).toNat

def tag (x : Row) (j : Int) := code (fun k => x (j+↑k.val))
def dormant (m : Nat) := m≠110 ∧ m≠73 ∧ m≠127

theorem same {x y : Row} {i j : Int} (e : ∀ k : Fin 7,x (i+↑k.val)=y (j+↑k.val)) :
    tag x i=tag y j := congrArg code (funext e)

theorem before (b c : Bool) (t : Nat) (j : Int) (l : j+6≤0) :
    dormant (tag (ray (input b c) t) j) := by
  have table : ∀ s : Fin 5,∀ i : Fin 8,dormant (tag (ray ether s.val) i.val) := by
    unfold dormant;decide +kernel
  let i : Fin 8 := ⟨(j%8).toNat,by omega⟩
  have e : tag (ray (input b c) t) j=tag (ray ether (t%5)) i.val := by
    apply same
    intro k
    rw [(left b c).after _ _ (by omega),phase]
    exact spatial _ (by unfold i;dsimp;omega)
  rw [e]
  exact table ⟨t%5,by omega⟩ i

def compressed (b c : Bool) (d : Nat) :=
  tag (atRay b c (610+(155-d)%20)) (82-↑d)

theorem table (b c : Bool) :
    compressed b c 0=127 ∧ compressed b c 1=73 ∧ compressed b c 2=110 ∧
    ∀ d : Fin 86,dormant (compressed b c (d.val+3)) := by
  unfold dormant
  cases b <;> cases c <;> decide +kernel

def offset (n : Nat) := 648+40*n
def date (n : Nat) := 763+40*n

theorem nearby (n : Nat) (b c : Bool) {t : Nat}
    (l : date n≤t+86) (u : t≤date n+2) :
    tag (ray (input b c) t) (↑t-↑(offset n)-35)=compressed b c (date n+2-t) := by
  unfold compressed
  apply same
  intro k
  unfold date offset at *
  rw [settled b c (by omega) (by omega) (by omega)]
  congr 2 <;> omega

theorem marker (n : Nat) (b c : Bool) :
    let test := fun t : Nat => tag (ray (input b c) t) (↑t-↑(offset n)-35)
    (∀ t,t<date n → dormant (test t)) ∧ test (date n)=110 ∧
    test (date n+1)=73 ∧ test (date n+2)=127 := by
  obtain ⟨a,v,w,z⟩ := table b c
  dsimp only
  refine ⟨fun t l => ?_,?_,?_,?_⟩
  · by_cases h : date n≤t+86
    · rw [nearby _ _ _ h (by omega)]
      have x := z ⟨date n-t-1,by omega⟩
      dsimp only at x
      rwa [show date n-t-1+3=date n+2-t by omega] at x
    exact before b c _ _ (by unfold date offset at *;omega)
  · rw [nearby _ _ _ (by omega) (by omega),show date n+2-date n=2 by omega,w]
  · rw [nearby _ _ _ (by omega) (by omega),show date n+2-(date n+1)=1 by omega,v]
  rw [nearby _ _ _ (by omega) (by omega),Nat.sub_self,a]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
