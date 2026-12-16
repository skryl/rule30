import Rule30.CanalClimbCycle

/-! The last intact station is visible at every tick. The three
successive links first finish at ticks 3, 8 and 15 of a cycle. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Ancestry

def Face (x : Row) (d : Int) (p : Nat) :=
  Lower x d p ∧ ¬hit x d ∧ ¬Lower x (d+41) (p+12)

variable {x : Row} {d : Int} {i j n : Nat}

def gap : Nat → Nat
  | 0 => 13
  | 1 => 8
  | 2 => 38
  | 3 => 33
  | 4 => 34
  | 5 => 33
  | 6 => 31
  | 7 => 17
  | 8 => 8
  | 9 => 39
  | 10 => 32
  | 11 => 26
  | 12 => 7
  | 13 => 2
  | 14 => 36
  | 15 => 23
  | _ => 13

set_option maxHeartbeats 4000000 in
private theorem marks : ∀ i : Fin 17, let a := stage i.val
    41≤a.width ∧ (clock a.phase=true ∨ a.word.testBit 0=false) ∧
    gap i.val<41 ∧ a.word.testBit (gap i.val) ≠ ground (a.phase+12) (40-gap i.val) := by
  decide +kernel

theorem face (h : (stage i).At x d) (r : i≤16) : Face x d (stage i).phase := by
  obtain ⟨l,k,u,g⟩ := marks ⟨i,by omega⟩
  dsimp only at l k u g
  refine ⟨h.1,?_,?_⟩
  · rintro ⟨f,e⟩
    have z : (stage i).word.testBit 0=x (d+1) := by simpa using h.2 0 (by omega)
    rw [h.1.current] at f
    simp [z,e,f] at k
  intro w
  apply g
  rw [h.2 _ (by omega),show d+1+↑(gap i)=d+41-↑(40-gap i:Nat) by omega,w]

def built (i : Nat) := if i<3 then 0 else if i<8 then 1 else if i<15 then 2 else 3

theorem count (r : i≤16) : built i + lag (16-i) = 3 := by
  have h : ∀ k : Fin 17, built k.val + lag (16-k.val) = 3 := by decide +kernel
  exact h ⟨i,by omega⟩

def Installed (x : Row) (d : Int) (n : Nat) :=
  (stage 0).At (run x (16*n)) (d+123*↑n)

theorem Installed.route (h : Installed x d n) (u : j<n) (r : i≤16) :
    (stage (16-i)).At (run x (16*j+i)) (d+123*↑j+41*↑(built i)) := by
  have z := through h (show j+1≤n by omega)
  have q := history z (k:=16-i) (by omega) (by omega)
  have k := count r
  rwa [show 16*(j+1)-(16-i)=16*j+i by omega,
       show d+123*↑(j+1:Nat)-41*↑(lag (16-i))=d+123*↑j+41*↑(built i) by omega] at q

theorem Installed.exact (h : Installed x d n) (u : j<n) (r : i≤16) :
    Face (run x (16*j+i)) (d+123*↑j+41*↑(built i)) (stage (16-i)).phase :=
  face (h.route u r) (by omega)

end Rule30.CanalClimb
