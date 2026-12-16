import Rule30.PentaVeilEcho

/-! Any event test on a fixed set of moving rays bounded on the
west sees identical possibilities, even when it uses a clock whose
period divides twice the board period times any odd number. The
test may inspect every future tick and every site farther east. -/
namespace Rule30.Penta.Veil.Echo
open Rotor.Front.Pair.Compass.Queue (Panel)
open Ruler (frame)
set_option Elab.async false
variable {q : Panel} {a b c u v : Nat}

abbrev Window := Nat → Nat → Bool
abbrev Detector := Nat → Window → Prop

def view (x : Row) (i : Int) (t : Nat) : Window :=
  fun u v => frame x (t+u) (i+↑v)

def sees (x : Row) (i : Int) (clock cut : Nat) (D : Detector) :=
  ∃ t, cut≤t ∧ D (t%clock) (view x i t)

def Fits (q : Panel) (clock : Nat) := ∃ c, c%2=1 ∧ clock ∣ 2*q.P*c

theorem copied {clock : Nat} (fit : Fits q clock) (par : a%2=b%2)
    (i : Int) (cut t : Nat) :
    ∃s, cut≤s ∧ s%clock=t%clock ∧ view (q.stream a) i s=view (q.stream b) i t := by
  obtain ⟨c,odd,d⟩ := fit
  obtain ⟨n,g⟩ := deep q i
  obtain ⟨δ,l,v,e⟩ := later q a b c cut n par odd
  refine ⟨δ+t,by omega,?_,?_⟩
  · obtain ⟨r,f⟩ := Nat.dvd_trans d v
    rw [f,Nat.add_comm,Nat.add_mul_mod_self_left]
  funext u w
  rw [view,view,Nat.add_assoc]
  exact e _ _ (by omega)

theorem transfer {clock : Nat} (fit : Fits q clock) (par : a%2=b%2)
    (i : Int) (u v : Nat) (D : Detector) :
    sees (q.stream b) i clock u D → sees (q.stream a) i clock v D := by
  rintro ⟨t,_,g⟩
  obtain ⟨s,h,e,f⟩ := copied fit par i v t
  exact ⟨s,h,by rwa [e,f]⟩

theorem same {clock : Nat} (fit : Fits q clock) (par : a%2=b%2)
    (i : Int) (u v : Nat) (D : Detector) :
    sees (q.stream a) i clock u D ↔ sees (q.stream b) i clock v D :=
  ⟨transfer fit par.symm i u v D,transfer fit par i v u D⟩

theorem cofinal {clock : Nat} (fit : Fits q clock) (a : Nat)
    (i : Int) (t : Nat) (D : Detector)
    (e : D (t%clock) (view (q.stream a) i t)) (cut : Nat) :
    sees (q.stream a) i clock cut D :=
  transfer fit (a:=a) (b:=a) rfl i 0 cut D ⟨t,Nat.zero_le _,e⟩

end Rule30.Penta.Veil.Echo
