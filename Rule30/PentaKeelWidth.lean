import Rule30.PentaKeelRate

/-! The first reading is fixed. At each visit before freezing,
the field width is then determined by the visit number alone. -/
namespace Rule30.Penta.Keel
open Sail (panel ray)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem root (w : Word) : bit (board w) 0=true := by
  have h : panel.tap 0<ray 0 := by
    have := (panel.geometry 0).1
    rw [←where_at,ray,ray];omega
  have p := panel.periodic 0 0 (seed w) _ h
  rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,panel.fromSeed 0,Nat.mul_zero] at p
  rw [bit,site,decode,if_pos rfl,Nat.mul_zero,Int.natCast_zero,Int.add_zero]
  rw [Rule30.run,board,show start.j=0 from rfl,p]
  decide +kernel

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

theorem second :
    width (walk p X 1)=2 ∧ Fits 1 (state p X 1) := by
  have a : walk p X 1=stamp 0 (probe 0 0 [] false (some true)) := by
    rw [show 1=0+1 from rfl,walk,walk]
    change step p 0 (bit X 0)=_
    have z : alarm 0=false := by rw [alarm,width,Nat.log2_zero];decide
    rw [root,step,z];rfl
  unfold state
  rw [a,measure,read]
  have e : ceiling (fields (probe 0 0 [] false (some true)))=2 := rfl
  rw [size,e,show (2:Nat).log2=1 from @Nat.log2_two_pow 1,width,Nat.log2_zero]
  exact ⟨rfl,by unfold Fits;decide⟩

theorem rate (l : Short p) (i : Nat) (z : 0<i)
    (b : ∀k<i,alarm (walk p X k)=false) :
    width (walk p X i)=i+1 ∧ Fits i (state p X i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases g : i=0
    · subst i;exact second p w
    obtain ⟨d,f⟩ := ih (by omega) (fun k a => b k (by omega))
    have h := b i (by omega)
    have y := (sane p X i).1.symm.trans h
    rw [next p X rfl y]
    refine ⟨?_,fits p l i _ f _⟩
    rw [walk]
    change width (step p (walk p X i) (sample p X i))=_
    rw [step,if_neg (by rw [h];decide),measure]
    exact pace p l i _ f _ _ d

def atWidth (n : Nat) (c : Job) := put (2^n) (2+(done c).toNat) (fields c)

theorem date (l : Short p) (i : Nat) (z : 0<i)
    (b : ∀k<i,alarm (walk p X k)=false) :
    walk p X i=atWidth (i+1) (state p X i) := by
  have d := (rate p w l i z b).1
  cases i with
  | zero => omega
  | succ i =>
    have h := b i (by omega)
    have y := (sane p X i).1.symm.trans h
    rw [next p X rfl y]
    rw [walk] at d ⊢
    change width (step p (walk p X i) (sample p X i))=_ at d
    change step p (walk p X i) (sample p X i)=_
    rw [step,if_neg (by rw [h];decide)] at d ⊢
    rw [measure] at d
    rw [←d]
    rfl

end Rule30.Penta.Keel
