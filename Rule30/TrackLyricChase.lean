import Rule30.TrackLyricEpoch

/-! A bounded deviation from speed one follows a fixed phase of
the 143-cell exterior. Once a ray sees a positive report, the same
observation returns exactly, infinitely often. -/
namespace Rule30.TrackLyric.Chase
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 850000

def steer (t : Nat) : Int := 582-↑((40*t+132)%572:Nat)
def site (t : Nat) : Int := steer t+t
def high (x : Row) (t : Nat) := run x t (site t)=true
def signal (x : Row) (t : Nat) :=
  ∀i : Fin 12,run x t (577+↑t+↑i.val)=(2408:Nat).testBit i.val

def edge (s : Nat) : Int := 597+858*↑s
def span (s : Nat) : Nat := 572*4^(196+286*s)
def ready (x : Row) (s : Nat) := ∀j,edge s<j → frame x 572 j=x j

theorem bounds (t : Nat) : 14≤steer t ∧ steer t≤582 := by
  unfold steer
  omega

theorem position (p : Nat) : site (572*p+11)=593+572*(p:Int) := by
  unfold site steer
  omega

theorem earlier {p t : Nat} (l : t<572*p+11) :
    site t<597+858*↑p-17-↑(t/2:Nat) := by
  by_cases e : t+1<572*p
  · have a := (bounds t).2
    unfold site
    omega
  have a : (40*t+132)/572<40*p+1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have b : 40*p≤(40*t+132)/572 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have z := Nat.mod_add_div (40*t+132) 572
  unfold site steer
  omega

theorem phase (t : Nat) : (38+site t+39*↑t)%143=59 := by
  unfold site steer
  omega

variable {x : Row} {s : Nat}

theorem full (h : ready x s) (n : Nat) : Three.Repeats x (edge s) (3*n) (572*4^n) := by
  induction n with
  | zero =>
    intro t j l
    have r := Ruler.same (a:=edge s+1) (x:=frame x 572) (y:=x)
      (fun i a => h i (by omega)) t (edge s-j) (by omega)
    rw [←Ruler.add,Nat.add_comm] at r
    rw [Nat.pow_zero,Nat.mul_one]
    unfold Cascade.frame
    unfold frame at r
    rwa [show edge s+↑(t+572:Nat)-j=edge s-j+↑(t+572:Nat) by omega,
      show edge s+↑t-j=edge s-j+↑t by omega]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 4]
    exact Three.three ih (by omega)

/-- Fixed address offset, with an explicit period valid from tick zero. -/
theorem replay (h : ready x s) (t n : Nat) (i : Int) (l : 14≤i) :
    frame x (t+span s*n) i=frame x t i :=
  Epoch.period (full h (196+286*s)) t n (by unfold edge;omega)

theorem returns (h : ready x s) (t n : Nat) :
    high x (t+span s*n) ↔ high x t := by
  have q : steer (t+span s*n)=steer t := by
    unfold steer span
    rw [Nat.mul_assoc]
    omega
  change frame x (t+span s*n) (steer (t+span s*n))=true ↔ frame x t (steer t)=true
  rw [q,replay h t n _ (bounds t).1]

theorem straight (h : ready x s) (t n : Nat) :
    signal x (t+span s*n) ↔ signal x t := by
  apply forall_congr'
  intro i
  have v := replay h t n (577+i.val) (by omega)
  unfold frame at v
  rw [show (577:Int)+↑i.val+↑(t+span s*n:Nat)=577+↑(t+span s*n:Nat)+↑i.val by omega,
    show (577:Int)+↑i.val+↑t=577+↑t+↑i.val by omega] at v
  rw [v]

theorem later (s t cut : Nat) : cut≤t+span s*cut := by
  have p : 1≤span s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have a := Nat.mul_le_mul_right cut p
  omega

end Rule30.TrackLyric.Chase
