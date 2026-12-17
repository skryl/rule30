import Rule30.BobbinOrbitControl
import Rule30.BobbinStationFlight

/-!
Each newly written contiguous Y returns on its own strictly eastern
ray. Arbitrarily many different rays can be observed at the same
contact, even while the controller keeps making new choices.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Holly.Home (period)
open Quad.Command.BobbinStation.Flight (Blank)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def gap := Quad.Command.BobbinStation.Flight.span
def birth (i : Nat) := stamp (3*i+2)+305
def visit (k : Nat) := stamp (3*k)
def depth (i : Nat) := 64023+birth i
def reaches (i t : Nat) := ∃ q, t=birth i+gap (depth i) q
def address (i t : Nat) : Int := 2426+↑t-↑(birth i)
def block (x : Row) (j : Int) := printout (view x (j-2426))

theorem blank (b : Bool) : Blank (row b) 64022 :=
  fun _ h => HiddenTile.Holly.Home.Four.Station.Tag.east (!b) _ (by omega)

theorem shown {i t : Nat} (h : reaches i t) :
    block (run (row false) t) (address i t)=Y := by
  obtain ⟨q,u⟩ := h
  rw [u]
  have z (j : Int) (l : 2426≤j) :
      view (run (row false) (birth i+gap (depth i) q))
        (address i (birth i+gap (depth i) q)-2426) j=run (row false) (birth i) j := by
    rw [view,show address i (birth i+gap (depth i) q)-2426+j=j+↑(gap (depth i) q)
      by unfold address;omega,Nat.add_comm (birth i)]
    exact Quad.Command.BobbinStation.Flight.copies (blank false) _ _ _ _ (by unfold depth;omega)
  rw [block,printout,z _ (by decide),z _ (by decide),z _ (by decide),
    z _ (by decide),z _ (by decide)]
  exact (growing i).2.2.2

theorem spacing (i j t : Nat) :
    address i t-address j t=208611*(↑j-↑i) := by
  unfold address birth stamp period
  omega

theorem east {i k : Nat} (h : i<k) : 64022<address i (visit k) := by
  unfold address birth visit stamp period
  omega

private theorem align (b d : Nat) :
    ∃ k q : Nat, 208611*k=b+2^d*q := by
  induction d with
  | zero => exact ⟨b,208610*b,by simp;omega⟩
  | succ d ih =>
    obtain ⟨k,q,h⟩ := ih
    by_cases e : q%2=0
    · refine ⟨k,q/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega,h]
    refine ⟨k+2^d,(q+208611)/2,?_⟩
    rw [Nat.mul_add,h,Nat.pow_succ,Nat.mul_assoc,show 2*((q+208611)/2)=q+208611 by omega,
      Nat.mul_add,Nat.mul_comm (2^d) 208611]
    omega

theorem later (i limit : Nat) :
    ∃ k, limit<k ∧ i<k ∧ reaches i (visit k) := by
  obtain ⟨k,q,e⟩ := align (birth i) (depth i)
  let r := k+2^depth i*(limit+1)
  have eq : visit r=birth i+gap (depth i) (q+208611*(limit+1)) := by
    rw [show visit r=208611*r by unfold visit stamp period;omega,gap,Quad.Command.BobbinStation.Flight.span]
    unfold r
    rw [Nat.mul_add,e,Nat.add_mul,Nat.mul_comm q,Nat.mul_comm (208611*(limit+1)),
      ←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 208611 (2^depth i)]
    omega
  have lower : limit+1≤2^depth i*(limit+1) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have a : birth i≤visit r := by rw [eq];omega
  refine ⟨r,by unfold r;omega,?_,_,eq⟩
  unfold visit birth stamp period at a
  omega

def serial : Nat → Nat
  | 0 => 0
  | k+1 => serial k+2^depth (serial k)

theorem ordered {i j : Nat} (lt : i<j) : serial i<serial j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [serial]
    have p : 0<2^depth (serial j) := Nat.pow_pos (by decide)
    by_cases e : i=j
    · subst i;omega
    have := ih (by omega)
    omega

theorem prior {i j t : Nat} (le : i≤j) (h : reaches (serial j) t) :
    reaches (serial i) t := by
  induction j with
  | zero => rwa [show i=0 by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · rwa [e]
    apply ih (by omega)
    obtain ⟨q,d⟩ := h
    rw [d]
    have a : depth (serial j)≤depth (serial (j+1)) := by
      have u := ordered (show j<j+1 by omega)
      unfold depth birth stamp period
      omega
    have b : birth (serial (j+1))=birth (serial j)+208611*2^depth (serial j) := by
      rw [serial]
      unfold birth stamp period
      omega
    let u := depth (serial (j+1))-depth (serial j)
    refine ⟨208611+q*2^u,?_⟩
    unfold gap Quad.Command.BobbinStation.Flight.span
    rw [b,show depth (serial (j+1))=u+depth (serial j) by unfold u;omega,
      Nat.pow_add,←Nat.mul_assoc,Nat.add_mul,Nat.add_assoc]

end Rule30.ForwardLoom.Bobbin.Orbit
