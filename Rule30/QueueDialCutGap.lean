import Rule30.QueueDialCutPrefix

/-! Each previous command leaves enough space for all the smaller
candidate delays. This holds even if no symbol was appended. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
open Pulse (Word)
open Tint (power)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

def delay (k : Nat) := power p w (3*k)
def cut (n k : Nat) := Gauge.age p w n-delay p w k

def entry (s : Nat) := ∃n v,Prism.path p w (Tint.output p w) n s v

theorem grows {k l : Nat} (h : k<l) : delay p w k<delay p w l :=
  Nat.lt_of_lt_of_le (Tint.later p w (3*k)) (Tint.earlier p w (by omega))

theorem multiple (n : Nat) : delay p w n∣Gauge.age p w n := by
  refine ⟨body (flow p w n)/2+1,?_⟩
  rw [delay,Tint.unit,Gauge.age,Gong.release,Gauge.front,Nat.mul_assoc]
  congr 1
  have := twice (flow p w n);omega

theorem marked (n k : Nat) (l : k≤n) : delay p w k∣cut p w n k :=
  Nat.dvd_sub (Nat.dvd_trans (divides p w (show 3*k≤3*n by omega)) (multiple p w n))
    (Nat.dvd_refl _)

theorem margin (n : Nat) (live : flow p w n≠[]) :
    Gauge.age p w n+delay p w n<Gauge.age p w (n+1) := by
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases g : flow p w n with
    | nil => contradiction
    | cons b v => exact ⟨b,v,rfl⟩
  let j := Gauge.rank p w n
  have gap := Gauge.gap j b v
  have y : 2^j*2<2^j*(10-2*b.toNat) :=
    Nat.mul_lt_mul_of_pos_left (by cases b <;> decide) (Nat.two_pow_pos _)
  have a : Gauge.rank p w (n+1)=j+3 := by unfold j Gauge.rank;omega
  rw [Gauge.age,delay,Tint.unit,Gauge.front,Gauge.age,e,a,
    ForwardLoom.Spur.Walker.symbols p w n b v e]
  apply Nat.lt_of_lt_of_le (show Gong.release j (b::v)+2^j*2<Gong.release (j+3) v by omega)
  rw [Gong.release,Gong.release,Queue.append]
  exact Nat.mul_le_mul_left _ (by omega)

theorem before (n k : Nat) (live : flow p w n≠[]) (l : k<n) :
    0<cut p w n k ∧ cut p w n k+delay p w k=Gauge.age p w n := by
  cases n with
  | zero => omega
  | succ n =>
    have a := margin p w n (Gauge.prior p w (n+1) live n (by omega))
    have g : delay p w k≤delay p w n := Tint.earlier p w (by omega)
    unfold cut;omega

theorem ordered (n : Nat) (l : ∀i<n,flow p w i≠[]) (k : Nat) (g : k≤n) :
    Gauge.age p w k≤Gauge.age p w n := by
  induction n with
  | zero => rw [show k=0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases e : k=n+1
    · rw [e];exact Nat.le_refl _
    have := ih (fun i h => l i (by omega)) (by omega)
    have := margin p w n (l n (by omega))
    omega

theorem inside (n k d : Nat) (live : flow p w n≠[]) (l : k<n) (h : d≤delay p w k) :
    entry p w (cut p w n k+d) ↔ d=delay p w k := by
  have a := (before p w n k live l).2
  have f := fun i (g : i<n) => Gauge.prior p w n live i (by omega)
  constructor
  · rintro ⟨m,v,g⟩
    obtain ⟨r,z,_⟩ := (Prism.route ..).mp g
    by_cases u : n≤m
    · have := ordered p w m r n u;omega
    cases n with
    | zero => omega
    | succ n =>
      have := ordered p w n (fun i y => f i (by omega)) m (by omega)
      have := margin p w n (f n (by omega))
      have : delay p w k≤delay p w n := Tint.earlier p w (by omega)
      omega
  rintro rfl
  exact ⟨n,_,(Prism.route ..).mpr ⟨f,a,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
