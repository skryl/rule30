import Rule30.CopperCarillonGroup

/-! Exact all-time stationary recognition. The listener ignores intervening bits, with two low guards to handle colliding eight-command groups. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

open Token
def listen (x : Row) (t : Nat) := watch x t ∧ watch x (t+period)
def date (j : Nat) := moment (j+20)
def hit (s : Stream) (j : Nat) :=
  j%8=0 ∧ Alarm s j ∧ s (j+8)=false ∧ s (j+16)=false

variable (s : Stream) (e : Row)

theorem stored (k : Nat) :
    previous s (k+1)=first ↔ s (8*k)=true := by
  rw [advance,after]
  split
  · simp [*]
  split <;> simp [*]

theorem twice (k : Nat) :
    previous s (k+2)=second ↔ s (8*k)=true ∧ s (8*k+8)=false ∧ s (8*k+10)=true := by
  rw [advance,after,Nat.mul_succ,←stored]
  cases a : s (8*k+8) <;> simp [a,show 8*k+8+2=8*k+10 by omega]

theorem aligned (k : Nat) :
    issued (previous s (k+2)) (s (8*(k+2))) (s (8*(k+2)+4)) ↔ hit s (8*k) := by
  rw [issued,twice,hit,Alarm,Nat.mul_mod_right,Nat.mul_add]
  change ((_ ∧ _ ∧ _) ∧ s (8*k+16)=false ∧ s (8*k+20)=true) ↔ _
  simp only [true_and,and_assoc,true_iff]
  exact ⟨fun ⟨a,b,c,d,f⟩ => ⟨a,c,f,b,d⟩,fun ⟨a,c,f,b,d⟩ => ⟨a,b,c,d,f⟩⟩

theorem lit (t : Nat) :
    watch (start s e) t ↔ ∃k,t=moment k ∧ store s (k+1)=hot := by
  rw [start,(install.station _ _ _).sounded]
  simp only [running,mark]

theorem twiceAt (t : Nat) :
    listen (start s e) t ↔ ∃k,t=moment k ∧ store s (k+1)=hot ∧ store s (k+2)=hot := by
  rw [listen,lit,lit]
  constructor
  · rintro ⟨⟨k,rfl,h⟩,l,e,f⟩
    have a : l=k+1 := by unfold moment period at e;omega
    exact ⟨k,rfl,h,by rw [a] at f;exact f⟩
  rintro ⟨k,rfl,h,f⟩
  exact ⟨⟨k,rfl,h⟩,k+1,by unfold moment period;omega,f⟩

theorem exact (t : Nat) : listen (start s e) t ↔ ∃j,hit s j ∧ t=date j := by
  rw [twiceAt]
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨n,i,r,d⟩ : ∃ n i : Nat,i<8 ∧ k=8*n+i := ⟨k/8,k%8,by omega,by omega⟩
    rw [d,double _ _ _ r] at h
    obtain ⟨u,y⟩ := h
    cases n with
    | zero =>
      have z := y.1
      exact False.elim ((show clear ≠ second by decide) z)
    | succ n =>
      cases n with
      | zero =>
        have z := y.1
        rw [advance,after] at z
        have b : previous s 0=clear := rfl
        rw [b] at z
        split at z <;> simp at z
      | succ n =>
        exact ⟨8*n,(aligned _ _).mp y,by unfold date;congr 1;omega⟩
  rintro ⟨j,h,rfl⟩
  obtain ⟨n,rfl⟩ := (Nat.dvd_iff_mod_eq_zero).mpr h.1
  refine ⟨_,rfl,?_⟩
  rw [show 8*n+20=8*(n+2)+4 by omega,double _ _ _ (by decide)]
  exact ⟨rfl,(aligned _ _).mpr h⟩

end Rule30.Copper.Carillon
