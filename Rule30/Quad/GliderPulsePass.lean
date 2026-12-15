import Rule30.Quad.GliderPulseApproach

/-! A train of idle records, followed by a NOR and a gain card,
brings the marked answer to an ordinary site. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler
open Tally (entry rest Stream Card Machine duration phase tile value answer)
open Threshold (idle)

variable {x : Row} {s : Stream} {j : Int} {q a b : Bool} {t u v r : Nat}

theorem between.join (h : between x t u) (g : between x u v) : between x t v := by
  intro d l z
  by_cases e : d<u
  · exact h d l e
  exact g d (by omega) z

theorem train (m : Machine (frame x t) j false s) (b0 : ∀ i<r,s i=idle)
    (dest : s r=.probe a b) (loc : j+↑t=592*↑r-78) :
    between x t (t+1932*r) := by
  induction r generalizing s t j with
  | zero => intro u l z;omega
  | succ r ih =>
    have h : Stage x t j false s idle := ⟨m,b0 0 (by omega)⟩
    have m' : Machine (frame x (t+1932)) (j-2524) false (rest s 1) := h.continue
    have d : rest s 1 r=.probe a b := by rw [rest,Nat.add_comm];exact dest
    have z := ih m' (fun i hi => b0 (1+i) (by omega)) d (by omega)
    rw [show t+1932*(r+1)=t+1932+1932*r by omega]
    apply between.join _ z
    by_cases last : r=0
    · rw [last] at dest
      exact idleQuiet h dest (by omega)
    intro u l v
    exact h.low l v (by omega)

theorem finalProbe (m : Machine (frame x t) j false s)
    (c : s 0=probe) (loc : j-2524+↑(distance q)+↑t= -1757) :
    shows x (t+wait q) q ∧ between x t (t+wait q) := by
  have h : Stage x t j false s probe := ⟨m,c⟩
  exact read h.launch q loc

theorem pass (m : Machine (frame x t) j false s)
    (c : s 0=.probe a b) (g : s 1=.gain) (l : s 2=probe) (loc : j+↑t= -78) :
    shows x (t+offset (answer a b)) (answer a b) ∧ between x t (t+offset (answer a b)) := by
  let q := answer a b
  let d := duration (.probe a b) false
  have a0 : Stage x t j false s (.probe a b) := ⟨m,c⟩
  have a1 : Stage x (t+d) (j-2524) q (rest s 1) .gain := ⟨a0.continue,g⟩
  have z : d=1932+23*q.toNat := rfl
  have y : d+duration .gain q=incoming q := by rw [z];cases q <;> decide
  have x1 : gainPos q+23*q.toNat=1437 := by cases q <;> decide
  have x2 : incoming q+distance q=5893 := by cases q <;> decide
  have x3 : incoming q+wait q=offset q := by cases q <;> decide
  have b0 := probeQuiet a0 g loc
  have b1 := gainQuiet a1 l (by omega)
  have b2 := finalProbe (q:=q) a1.continue l (by omega)
  rw [show t+d+duration .gain q+wait q=t+offset (answer a b) by
    change _=t+offset q;omega] at b2
  exact ⟨b2.1,b0.join (b1.join b2.2)⟩

end Rule30.Quad.Glider.Pulse
