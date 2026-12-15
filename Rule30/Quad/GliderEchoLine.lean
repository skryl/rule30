import Rule30.Quad.GliderEchoSeed

/-! A periodic sublight observation line. It visits the first d stations
of every block of p. Its only input is a single ordinary cell. At the
first return that cell is the selected write, which is then used locally. -/
namespace Rule30.Quad.Glider.Echo
open Ruler (frame add)
open Packet Choice

def clockAt (i s : Nat) := 2148 + 7088*i + 46*s
def point (i s : Nat) : Int := -634 - 2178*↑i + 46*↑s
def sample (x : Row) (i s : Nat) := run x (clockAt i s) (point i s)

theorem moving (x : Row) (i s : Nat) :
    sample x i s = frame x (clockAt i s) (bus 0 i-29) := by
  rw [sample,frame,show bus 0 i-29+↑(clockAt i s)=point i s by
    unfold bus site clockAt point;omega]

theorem visit (m : Nat) (b : Bool) (i s : Nat) (e : s≤i) (a : b=true → s≤m) :
    Probe (frame (seed m b) (clock i+46*s)) (bus 0 i)
      (b && decide (m≤i)) (s == elapsed m b i) := by
  have h : s≤count (route m b) false i := by
    rw [waits]
    cases b
    · exact e
    exact Nat.le_min.mpr ⟨a rfl,e⟩
  have g := (start m b).visit i s h
  simpa only [command,waits,Nat.lt_succ_iff] using g

/-- Before the turn has accumulated m slow steps the sampled bit stays
quiet. At exactly m the same pulse reaches every station i ≥ m, at
different physical times. If the turn is absent there is no response. -/
theorem receive (m : Nat) (b : Bool) (i s : Nat) (e : s≤i) (a : b=true → s≤m) :
    sample (seed m b) i s = (b && (s==m)) := by
  have g := (visit m b i s e a).change.2
  rw [moving,show clockAt i s=clock i+46*s+34 by unfold clockAt clock;omega,add,g]
  cases b
  · rfl
  by_cases h : m≤i
  · simp [elapsed,h,Nat.min_eq_left h]
  simp [h,show s≠m by omega]

theorem restore (m : Nat) (b : Bool) (i s : Nat) (e : s≤i) (a : b=true → s≤m) :
    run (seed m b) (clockAt i s-34) (point i s-34)=false ∧
    run (seed m b) (clockAt i s+7) (point i s+7)=false := by
  have f := visit m b i s e a
  have h := f.after.2
  rw [←add] at h
  rw [show clockAt i s-34=clock i+46*s by unfold clockAt clock;omega,
    show clockAt i s+7=clock i+46*s+41 by unfold clockAt clock;omega,
    show point i s-34=bus 0 i-29+↑(clock i+46*s) by unfold point bus site clock;omega,
    show point i s+7=bus 0 i-29+↑(clock i+46*s+41) by unfold point bus site clock;omega]
  exact ⟨f.before.2,h⟩

theorem consume (m i : Nat) (e : m≤i) :
    run (seed m true) (clockAt i m+1) (point i m)=true := by
  have g := (visit m true i m e (fun _ => Nat.le_refl _)).reply
  rw [address_eq,if_pos (by simp [e]),←add,elapsed,if_pos rfl,Nat.min_eq_left e,
    show (m==m)=true by simp] at g
  rw [show clockAt i m+1=clock i+46*m+35 by unfold clockAt clock;omega,
    show point i m=bus 0 i-29-1+↑(clock i+46*m+35) by unfold point bus site clock;omega]
  exact g

structure Line where
  p : Nat
  d : Nat
  positive : 0<d
  faster : d<p

namespace Line

def station (l : Line) (s : Nat) := l.p*(s/l.d)+s%l.d
def tick (l : Line) (s : Nat) := clockAt (l.station s) s
def cell (l : Line) (s : Nat) := point (l.station s) s
def read (l : Line) (x : Row) (s : Nat) := run x (l.tick s) (l.cell s)

theorem ahead (l : Line) (s : Nat) : s≤l.station s := by
  have h := Nat.mul_le_mul_right (s/l.d) (Nat.le_of_lt l.faster)
  have g := Nat.mod_add_div s l.d
  unfold station
  omega

theorem block (l : Line) (s : Nat) :
    l.station (s+l.d)=l.station s+l.p ∧
    l.tick (s+l.d)=l.tick s+(7088*l.p+46*l.d) ∧
    l.cell (s+l.d)=l.cell s-(2178*↑l.p-46*↑l.d) := by
  have h : l.station (s+l.d)=l.station s+l.p := by
    rw [station,station,Nat.add_div_right _ l.positive,Nat.add_mod_right,Nat.mul_add,Nat.mul_one]
    omega
  unfold tick cell clockAt point
  rw [h]
  omega

theorem speed (l : Line) (s : Nat) :
    l.cell (s+1)<l.cell s ∧
    l.cell s-l.cell (s+1)<↑(l.tick (s+1))-↑(l.tick s) := by
  have eq (n : Nat) : l.station n=n+(l.p-l.d)*(n/l.d) := by
    rw [station,Nat.mul_sub_right_distrib]
    have a := Nat.mod_add_div n l.d
    have b := Nat.mul_le_mul_right (n/l.d) (Nat.le_of_lt l.faster)
    omega
  have h := Nat.mul_le_mul_left (l.p-l.d)
    ((Nat.le_div_iff_mul_le l.positive).2 (Nat.le_trans (Nat.div_mul_le_self s l.d) (show s≤s+1 by omega)))
  have e : l.station s<l.station (s+1) := by rw [eq,eq];omega
  unfold cell tick point clockAt
  omega

theorem exact (l : Line) (m : Nat) (b : Bool) (s : Nat) (a : b=true → s≤m) :
    l.read (seed m b) s = (b && (s==m)) := receive m b _ s (l.ahead s) a

theorem alarm (l : Line) (m : Nat) (b : Bool) :
    (∃ s, l.read (seed m b) s=true) ↔ b=true := by
  constructor
  · rintro ⟨s,h⟩
    by_cases u : b=true
    · exact u
    rw [l.exact _ _ _ (fun a => False.elim (u a)),Bool.and_eq_true] at h
    exact h.1
  rintro rfl
  exact ⟨m,by simp [l.exact m true m (by simp)]⟩

theorem first (l : Line) (m : Nat) :
    (∀ s<m,l.read (seed m true) s=false) ∧ l.read (seed m true) m=true := by
  constructor
  · intro s h
    rw [l.exact _ _ _ (fun _ => Nat.le_of_lt h)]
    simp [Nat.ne_of_lt h]
  simp [l.exact m true m (by simp)]

theorem ratio (l : Line) (n : Nat) :
    l.station (l.d*n)=l.p*n ∧
    l.tick (l.d*n)=2148+(7088*l.p+46*l.d)*n ∧
    l.cell (l.d*n)= -634-(2178*↑l.p-46*↑l.d)*↑n := by
  have h : l.station (l.d*n)=l.p*n := by
    rw [station,Nat.mul_div_cancel_left _ l.positive,Nat.mul_mod_right,Nat.add_zero]
  refine ⟨h,?_,?_⟩
  · rw [tick,h,clockAt,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.add_assoc]
  rw [cell,h,point,Int.natCast_mul,Int.natCast_mul,Int.sub_mul,Int.mul_assoc,Int.mul_assoc]
  omega

end Line
end Rule30.Quad.Glider.Echo
