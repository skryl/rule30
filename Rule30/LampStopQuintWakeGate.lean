import Rule30.LampStopQuintWakeCycle

/-!
Each three-variable Boolean function appears at a single raw site
within the first six rows of every round. The site and age depend
only on the truth table. Index i selects the low two input bits, and
b selects the high bit.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def layer (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => layer (evolve w) t

theorem Known.layers {x : Row} {j : Int} {n w : Nat} (h : Known x j n w)
    (t : Nat) : Known (run x t) (j+t) (n-2*t) (layer w t) := by
  induction t generalizing x n j w with
  | zero => simpa [run,layer]
  | succ t ih =>
    have e : Known (step x) (j+1) (n-2) (evolve w) := by
      intro i l
      simp only [evolve,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,step,localRule]
      rw [show j+1+↑i-1=j+↑i by omega,show j+1+↑i+1=j+↑(2+i:Nat) by omega,
        show j+1+↑i=j+↑(1+i:Nat) by omega,h i (by omega),h (1+i) (by omega),h (2+i) (by omega)]
    rw [layer,Nat.add_comm t,run_add,show j+↑(1+t:Nat)=j+1+↑t by omega,
      show n-2*(1+t)=n-2-2*t by omega]
    exact ih e

def addresses : Nat :=
  (0xcd88783b25a12df1564af41e20bb869c2ba1342ae17684485460ab0504b98d5a136357031426b120175826663d2d2854c4841e00d9082c3681690b687f03f61480a5195c32e172322064028860600805242785600d501202d623e2a418380e41810a90594402002 <<< 0)
  ||| (0x12084c82c6d6833005603d21850f286dc35018b2a6057c35c1c84a084d83a25ab1318898aa898b2e985e026a1370caa8284321bc029869834ade629a018430e60412405d008e17e10d96d044205b6c705e83181b509f05404bc1570f5064c40419e0ad85083e8973 <<< 832)
  ||| (0x31c994046157812c8990a921830ce083042e16e0b8852c33e94b0200518c8653e0e1812c32c1c90d588140921a009ea7c43c603e2de28a02d81dd2a1070835edf790d87cc2d0d7c0c4b6b8b341d5098851c42a9d30ad07b429820d2c285503e21661261920428167 <<< 1664)
  ||| (0x8c841c175109011839614d0bf87280981380c124fc2b20070b087343dca2669a961d39e5390d888fcb765aa0b004fc42224650008c438e20332684c03de13b0b806604d26630dc49442bc1e10dc87e43b413a0aa88f52981c42df85702801a10d68730bc4233 <<< 2496)

abbrev Gate := Fin 256

def site (g : Gate) := (addresses >>> (13*g.val)) % 1024
def age (g : Gate) := (addresses >>> (13*g.val+10)) % 8
def result (g : Gate) (b : Bool) (i : Index) := g.val.testBit (4*b.toNat+i.val)

theorem correct (g : Gate) (b : Bool) (i : Index) :
    age g≤5 ∧ site g<size b i-2*age g ∧
    (layer (word b i) (age g)).testBit (site g)=result g b i := by
  revert g b i
  decide +kernel

theorem Live.gate {x : Row} {j : Int} {b : Bool} {i : Index} (h : Live x j b i)
    (g : Gate) : run x (age g) (j+age g+site g)=result g b i := by
  obtain ⟨_,l,e⟩ := correct g b i
  exact ((Known.layers (show Known _ _ _ _ from h.2) (age g)) _ l).trans e

end Rule30.LampStop.Quint.Wake
