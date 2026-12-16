import Rule30.PentaTollEyeFIFO

/-! The original raw affine return is one instance of the order
criterion. Read the translated preload first. -/
namespace Rule30.Penta.Toll.Eye
open Pitch (slide strip)
set_option Elab.async false
variable {Q : Type} (u : Station.Driver Q) {x : Row}

theorem muted {α : Type} (a : Nat → α) (w : Nat → Bool) (j n : Nat)
    (e : ∀i,j≤i → i<j+n → w i=false) : record a w j n=[] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [record,slide,names,e j (by omega) (by omega),if_neg (by decide)]
    exact ih _ (fun i l r => e i (by omega) (by omega))

theorem blankBefore (e : u.fits x) (g : u.Routes x) {i : Nat} (l : i<u.N) :
    u.contacts x i=false := by
  rw [(u.criterion e).mp g]
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨j,rfl,_⟩ := (u.supports i).mp a
  have := u.lower j
  omega

theorem earlyTape (e : u.fits x) (g : u.Routes x) :
    slide (inlet u x) u.N u.N=Pitch.start u.c u.s := by
  apply Pitch.extSlide
  intro i l a
  have v : i<u.N := l
  rw [inlet,names,(u.criterion e).mp g,←u.starts i v,u.holds,u.init i v,u.token,
    Station.Driver.initial]
  cases b : (Pitch.start u.c u.s)[i]? with
  | none => simp
  | some r =>
    cases r with
    | none => simp
    | some r =>
      have := Pitch.startRead u.c u.s u.d r i b
      simp [Station.Driver.label,this]

theorem startQueue (e : u.fits x) (g : u.Routes x) :
    received u x 0 (2*u.N)=Triad.beginAt u.s := by
  rw [received,Nat.two_mul,merge,Nat.zero_add,
    muted _ _ _ _ (fun _ _ r => blankBefore u e g (by omega)),List.nil_append]
  change strip (slide (inlet u x) _ _)=_
  rw [earlyTape u e g,Pitch.first]

theorem lampBlank (e : u.fits x) (g : u.Routes x) (k : Nat) (l : k≤2*u.N) :
    sentOut u x 0 k=[] := by
  apply muted
  intro i _ a
  obtain ⟨j,h,rfl,b⟩ := u.splitTurn i
  have v : j<u.N := by
    have := Nat.mul_le_mul_right j u.wide
    omega
  rw [u.eyeLamp e,u.answerAt _ _ _ b,blankBefore u e g v]
  rfl

theorem header (u : Station.Driver Q) : u.c.size≤u.N := by
  rw [Station.Driver.N,Pitch.lengthStart]
  exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr (begins _))

end Rule30.Penta.Toll.Eye
