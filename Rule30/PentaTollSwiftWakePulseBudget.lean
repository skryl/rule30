import Rule30.PentaTollSwiftWakePulseGate

/-!
A fixed path can reach every settled digit. When the observation
time doubles, advance one moving column. The new round's cost is
linear in its length and the previous width, whereas the available
time multiplies by two for every column traversed.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 1800000

def Budget (q : State) := 0≤q.site ∧ q.tick+32*q.width≤2^q.site.toNat

variable {x : Row} {c : State}

theorem Budget.step (l : Budget c) (x : Row) : Budget (c.next x) := by
  have h : (c.next x).width≤2*c.width := by
    change size c.output≤_
    unfold size
    split <;> omega
  have a : (c.next x).site=c.site+↑c.len+1 := rfl
  obtain ⟨p,v⟩ := l
  have bound := Nat.mul_le_mul v (show c.len+2≤2^(c.len+1) from Nat.lt_two_pow_self)
  have e : (c.next x).tick=c.tick+c.len*c.width := rfl
  refine ⟨by omega,?_⟩
  rw [show (c.next x).site.toNat=c.site.toNat+(c.len+1) by omega,Nat.pow_add]
  apply Nat.le_trans _ bound
  rw [Nat.mul_add,Nat.add_mul,show 32*c.width*c.len=32*(c.len*c.width) by
    rw [Nat.mul_assoc,Nat.mul_comm c.width]]
  omega

theorem Budget.round (l : Budget c) (x : Row) (m : Nat) : Budget (c.rounds x m) := by
  induction m with
  | zero => exact l
  | succ m ih => exact ih.step _

theorem basic : Budget (clock 16 20) ∧ Budget (clock 8 10) := by unfold Budget;decide

def start (j : Int) := 2^j.toNat
def path (t : Nat) : Int := ↑t.log2-↑t

theorem locate {j : Int} {t : Nat} (a : 0≤j) (l : start j≤t) (u : t<2*start j) :
    path t=j-↑t := by
  have p : 0<t := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l
  have q := (Nat.le_log2 (Nat.ne_of_gt p)).mpr l
  have r : t.log2<j.toNat+1 := by
    rw [Nat.log2_lt (Nat.ne_of_gt p),Nat.pow_succ,Nat.mul_comm]
    exact u
  unfold path
  omega

variable (b : Bank x c)

noncomputable def epoch (d i : Nat) := start (↑d+(b.cell i).site)

theorem early (g : Budget c) (d i : Nat) :
    0≤(b.cell i).site ∧ ready b i+62*gap i≤epoch b d i := by
  have h : Budget (b.cell i) := g.round _ _
  obtain ⟨a,p⟩ := h
  have v : start (b.cell i).site≤epoch b d i :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [b.width,Nat.pow_succ,←Nat.mul_assoc 5 (2^i) 2,show 5*2^i=gap i by rfl] at p
  have q : 0<gap i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  unfold start at v
  unfold ready
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
