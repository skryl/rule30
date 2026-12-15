import Rule30.CompassBellBridgeChannel
import Rule30.CompassBellPortWord

/-!
At a genuine Bell launch in the shifted code, the pair detects
exactly a marked one whose slot lies beyond a prescribed threshold.
The threshold can be set to zero. Other clock returns still occur.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open StationGap (Reads)

def marked (p : Target) (j : Nat) (w : Word) :=
  Bell.phase p j=p.mark ∧ w.head?=some true

def time (p : Target) (z j : Nat) (w : Word) := 32*Port.launch p z j w

variable (p : Target) (z j : Nat) (w : Word)

theorem odd_part : 13 ∣ Port.launch p z j w ↔ marked p j w := by
  have a := Port.residue p z j w
  have b : label (armed p j) w.head?=3 ↔ marked p j w := by
    rw [marked,←decide_eq_true_iff (p:=Bell.phase p j=p.mark),←armed]
    cases armed p j <;> cases w.head? with
    | none => decide
    | some b => cases b <;> decide
  rw [←b,←a,Nat.dvd_iff_mod_eq_zero]
  omega

private theorem end_div (h : 13 ∣ Port.launch p z j w) :
    13 ∣ Port.body p z j w+1 := by
  rw [Port.launch,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,alternates,sign] at h
  rw [Nat.dvd_iff_mod_eq_zero]
  split at h <;> omega

private theorem divide {a b c : Nat} (p : 0<a) : a*b ∣ a*c ↔ b ∣ c := by
  refine ⟨Nat.dvd_of_mul_dvd_mul_left p,?_⟩
  rintro ⟨v,rfl⟩
  exact ⟨v,(Nat.mul_assoc ..).symm⟩

theorem binary (k : Nat) : 2^k ∣ Port.launch p z j w ↔ k≤6*j := by
  rw [Port.launch,unit]
  constructor
  · intro h
    by_cases e : k≤6*j
    · exact e
    have a := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 6*j+1≤k)) h
    rw [Nat.pow_succ,divide (Nat.two_pow_pos _)] at a
    have b := (Port.shape p z j w).2
    omega
  intro e
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 e) _

theorem split (k : Nat) : 416*2^k ∣ time p z j w ↔ k≤6*j ∧ marked p j w := by
  rw [time,show 416*2^k=32*(13*2^k) by rw [←Nat.mul_assoc],
    divide (by decide : 0<32),←odd_part]
  constructor
  · intro a
    exact ⟨(binary p z j w k).mp (Nat.dvd_trans (Nat.dvd_mul_left _ _) a),
      Nat.dvd_trans (Nat.dvd_mul_right _ _) a⟩
  rintro ⟨e,h⟩
  obtain ⟨n,f⟩ := end_div p z j w h
  obtain ⟨m,g⟩ := Nat.pow_dvd_pow 2 e
  rw [Port.launch,unit,f,g]
  exact ⟨m*n,by ac_rfl⟩

theorem at_gate (i : Int) (lo : 9≤i) (hi : i<150) :
    frame seed (time p z j w+1) i=
    screen (label (armed p j) w.head?) i := by
  rw [upper _ _ lo]
  -- This finite view is used only for rays of the NOR gate below.
  have r := Port.residue p z j w
  rw [←r]
  have e : frame HeadPilot.seed (96+(time p z j w+1)) i=
      HeadPilot.live (Port.launch p z j w+3) i := by
    rw [HeadPilot.live,time,show 96+(32*Port.launch p z j w+1)=
      32*(Port.launch p z j w+3)+1 by omega]
  rw [e]
  have g := Bell.atRay (Port.launch p z j w+3) i.toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega : 0≤i)] at g

theorem gate_value :
    Bell.gate (frame seed (time p z j w+1))=true ↔ marked p j w := by
  have a := tested (armed p j) w.head?
  have e := evaluate a
  have v : Bell.gate (frame seed (time p z j w+1))=
      Bell.gate (screen (label (armed p j) w.head?)) := by
    rw [Bell.gate,Bell.gate,show 1=0+1 from rfl,HeadPilot.tick,HeadPilot.tick,Ruler.origin,Ruler.origin]
    rw [at_gate p z j w _ (by decide) (by decide),at_gate p z j w _ (by decide) (by decide),
      at_gate p z j w _ (by decide) (by decide)]
  rw [v,e,armed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  rfl

variable {d k : Nat}

theorem qualified (h : Period d (416*2^k)) :
    test (frame seed (time p z j w)) d ↔ k≤6*j ∧ marked p j w := by
  rw [channel,h,split]

theorem direct (lo : 12≤d) (le : d≤12+9*j) :
    test (frame seed (time p z j w)) d ↔ marked p j w := by
  rw [channel]
  constructor
  · intro h
    have a := (phase _).mp (h.prefix lo)
    exact ((split p z j w 0).mp (by simpa using a)).2
  intro g
  obtain ⟨n,e⟩ := (split p z j w (6*j)).mpr ⟨Nat.le_refl _,g⟩
  rw [closed lo,e]
  apply Transit.Stride.Repeat.multiple
  have c := reset.stride (by decide) (3*j)
  rw [show 4^(3*j)*416=416*2^(6*j) by
    rw [Nat.mul_comm,show 6*j=2*(3*j) by omega,Nat.pow_mul 2 2 (3*j)]] at c
  exact c.shrink (by omega)

theorem stationary (s t d : Nat) (u : s+t=time p z j w)
    (lo : 12≤d) (le : d≤12+9*j) :
    Reads (run (frame seed s) t) (↑t-↑(d/2)) d ↔ marked p j w := by
  rw [sensors,u,←channel,direct p z j w lo le]

theorem filter (n : Nat) :
    ∃ d, 12≤d ∧ ∀ q : Target, ∀ a i : Nat, ∀ v : Word,
      test (frame seed (time q a i v)) d ↔ n≤i ∧ marked q i v := by
  obtain ⟨d,l,_,h⟩ := every_period (6*n)
  refine ⟨d,l,?_⟩
  intro q a i v
  rw [qualified q a i v h,show 6*n≤6*i ↔ n≤i by omega]

end Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
