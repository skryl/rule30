import Rule30.CompassChange

/-!
A fixed word precedes each reported bit. An exact forward simulation
checks the additional cells used for timing against the next pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler

set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def phaseWord : Nat := 0x650e0cb92341da6468a72688f59660bff0a8421a01c99e72e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3664654498f2594a668200917103bd1ea1ad16c6ed048b03af4c832d6d86465f0f25ba1afe62ceb6ed93c00e315997a8dcf6b7111f6d7276b691c1f730f3404392b51b16115af7ad837d6d342656c99e3095569ae7470e74d8b31faefca7e7c7d0f87b98aba298dcdef5d594f6312605fea65f5904b177142532498120bf97c6b134dff4f560e4696040f6645cc832feba8f93c6de2bfe86b5b379d222a0cd7c421b3fc000df324305e0c8f51753232f4c2641b063ca181130ef31206f09a7247699b023f49fc8b3a31bdee6c779506e5e
def extended : Nat := 0x46a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c59743fe12b82723ff448968196e5114114fe781c7db9918289872ed9f0adb0dacd8f9266d27212301c52efb7e8f1b2a8f4a694e0e888a87c73767355b7077f70b5f83fb3fb128ebe555096295421e7cf1050f299367ef3b492ca070883e22cfbc67d3c668d7fdcc7408006bf66d8c2887d85a7835d0b8466ed84ca076c2222389ca28974e719bbce568aab23eeefc0aced1de9429d774d327103786064f7030e6056fd4205834ea5c0df9bf3e178e1c3e4670a0b0067995ed8721ebd28b32bb5a90cfadad684a179f21ab5cc892dd26583f7fcc3f8a94e60a51a540f18ee50cc570c0d77347a6ef5f50fb02449e2f1fee15fcc31361d32473f94278e33c8a73e8635b39b4db5510baba39ed47803c68b812e6725f5b7334b0544db7684d135f95f3f99d112f148f0ed50c900a227a777d9340222e38c54322cf8d098aa2ac260f8155f5670836b9a7d5dc68e1b0

def Phase (x : Row) := Fits x (-2352) 2648 phaseWord

private theorem longer : Packed clean (-3305) extended := by
  have h : Live clean := prepared _
  have l : Live (run clean 2634) := h.state 1
  apply fill (t:=2634) (n:=671) (u:=control >>> 1963) controllerWord
    (by decide +kernel) (by decide +kernel)
  intro i hi
  rw [frame,show (-2634:Int)-1-i+↑(2634:Nat)= -1-i by omega,l.2,wire_bits _ (by omega),
    Nat.testBit_shiftRight,show 1963+(671-1-i)=2633-i by omega]

theorem phaseClean : Phase (run clean 953) := by
  have e : LowEq (evolve extended 953) phaseWord 2648 := by decide +kernel
  intro i hi
  exact (packed_step longer 953 i).trans (e.read _ hi)

variable {x : Row}

theorem Live.phase (h : Live x) (n : Nat) : Phase (run x (2634*n+953)) := by
  have a := (h.arrival n).1
  have b := (receive ((show Live clean from prepared _).tape)).1
  intro i hi
  have u := phaseClean i hi
  rw [show (-2352:Int)+i=295-↑(2647-i:Nat) by omega,b] at u
  rw [show (-2352:Int)+i=295-↑(2647-i:Nat) by omega,a,u]

private def apartCheck (u d : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (!decide (LowEq u (phaseWord >>> d) (2648-2*d))) && apartCheck (E u) (d+1) n

private theorem cert : apartCheck (E phaseWord) 1 1317=true := by decide +kernel

private theorem overlap {d t n : Nat}
    (h : apartCheck (evolve phaseWord d) d n=true) (lo : d≤t) (hi : t<d+n) :
    ¬LowEq (evolve phaseWord t) (phaseWord >>> t) (2648-2*t) := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [apartCheck,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    by_cases e : d=t
    · subst t
      exact h.1
    refine ih (d:=d+1) ?_ (by omega) (by omega)
    rw [evolve_add]
    exact h.2

private theorem sameCone {x : Row} {j : Int} {t i n u : Nat}
    (h : Fits x j n u) (e : 2*t+i<n) :
    frame x t (j+i)=(evolve u t).testBit i := by
  induction t generalizing i with
  | zero => rw [origin,evolve,h _ (by omega)]
  | succ t ih =>
    rw [add,tick,evolve_add,show evolve (evolve u t) 1=E (evolve u t) by rfl,E_bit,
      show j+i+1=j+↑(i+1:Nat) by omega,show j+i+2=j+↑(i+2:Nat) by omega,
      ih (by omega),ih (by omega),ih (by omega)]

theorem Phase.unique (h : Phase x) (t : Nat) (lo : 0<t) (hi : t≤1317) :
    ¬Phase (run x t) := by
  intro p
  apply overlap (d:=1) (n:=1317) (t:=t) cert lo (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  unfold mask
  rw [Nat.testBit_and,Nat.testBit_and,
      show ((1:Nat) <<< (2648-2*t))-1=Rule30.Plan.Packed.ones (2648-2*t) by rfl,
      Rule30.Plan.Packed.ones_bit]
  by_cases e : i<2648-2*t
  · rw [← sameCone (t:=t) (i:=i) h (by omega),frame,
      show (-2352:Int)+i+t= -2352+↑(t+i:Nat) by omega,p _ (by omega),Nat.testBit_shiftRight]
  rw [decide_eq_false e,Bool.and_false,Bool.and_false]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
