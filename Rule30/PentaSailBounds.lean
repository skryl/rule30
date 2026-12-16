import Rule30.PentaReedUniversal

/-! The Reed address at any date has a polynomial search bound.
The bound uses no tap table and holds even at off-path dates. -/
namespace Rule30.Penta.Sail
open Veil (width cursor scan)
set_option Elab.async false

theorem digits (n : Nat) : cursor n≤width n ∧ 8^(width n)≤8*max 1 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : 0<n
    · obtain ⟨a,b⟩ := ih (n/8) (Nat.div_lt_self l (by decide))
      have f : width n=width (n/8)+1 := by rw [width,scan,dif_pos l];rfl
      have g : cursor n≤cursor (n/8)+1 := by
        rw [cursor,scan,dif_pos l]
        split <;> omega
      rw [f,Nat.pow_succ]
      refine ⟨by omega,?_⟩
      by_cases z : n/8=0
      · rw [z,show width 0=0 by rw [width,scan];simp,Nat.pow_zero];omega
      omega
    rw [show n=0 by omega]
    simp [width,cursor,scan]

def H (p : CTS.Program) (t : Nat) := 2^(Reed.address p t)

theorem positive (p : CTS.Program) (t : Nat) : 0<H p t := Nat.two_pow_pos _

theorem limit (p : CTS.Program) (t : Nat) : H p t≤16*(t+1) := by
  rw [H,Reed.address]
  split
  · rw [Veil.Boot.size]
    have b : 8^(width (t+2)-1)≤8^width (t+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have := (digits (t+2)).2
    omega
  rw [Veil.scale]
  have g : Reed.date p t≤t := by
    rw [Reed.date,Reed.high]
    exact Nat.le_trans (Nat.div_le_self ..)
      (Nat.le_trans (Nat.div_le_self ..) (Nat.div_le_self ..))
  obtain ⟨a,b⟩ := digits (Reed.date p t)
  have u : 8^(cursor (Reed.date p t))≤8^width (Reed.date p t) :=
    Nat.pow_le_pow_right (by decide) a
  split <;> omega

def size (t : Nat) := 2^t.log2
def block (t : Nat) := 2^(2*t.log2+20)
def floor (t : Nat) := block t*t

theorem binary (t : Nat) : 0<size t ∧ t<2*size t ∧ (t≠0 → size t≤t) := by
  refine ⟨Nat.two_pow_pos _,?_,fun h => (Nat.le_log2 h).mp (Nat.le_refl _)⟩
  by_cases h : t=0
  · have : 0<size t := Nat.two_pow_pos _;omega
  have l := (Nat.log2_lt (k:=t.log2+1) h).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at l
  unfold size;omega

theorem space (t : Nat) : block t=1048576*(size t*size t) := by
  rw [block,size,Nat.pow_add,Nat.mul_comm 2 t.log2,Nat.mul_two,Nat.pow_add,
    Nat.mul_comm _ (2^20)]

theorem divides (p : CTS.Program) (t : Nat) : 2^(Reed.address p t+1) ∣ block t := by
  have a : 2^(Reed.address p t)≤2^(t.log2+5) := by
    have := (binary t).2.1
    rw [Nat.pow_add,show 2^5=32 by rfl,←size,←H]
    have := limit p t
    omega
  have b : Reed.address p t≤t.log2+5 := by
    rw [←Nat.le_log2 (Nat.ne_of_gt (Nat.two_pow_pos _)),Nat.log2_two_pow] at a
    exact a
  exact Nat.pow_dvd_pow 2 (by omega)
end Rule30.Penta.Sail
