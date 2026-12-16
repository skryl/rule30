import Rule30.PentaMirrorRollPack

/-! A panel tests only cells in its own group. A two-site change
starts the unique eastbound marker. With the blank tile there are
no contacts at any time. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


open Brake (jump pace)

def pass (p : Nat → Color) (z : Strip) (i : Nat) :=
  if p i=.go then false else lit (fun a => z.right i a.toNat) 0

variable {D N i k t : Nat} (g : Good D N)
include g

theorem location (k : Nat) : panel D N (place D N k)=flash k := by
  unfold panel
  rw [one g (show covers D N (place D N k) k from ⟨Nat.le_refl _,Brake.farther g _⟩)]
  simp

theorem localWord (k : Nat) (x : Row) :
    pass (panel D N) (pack D N x) (place D N k)=lit x (date D N k) := by
  have a : flash k≠Color.go := by unfold flash;split <;> decide
  rw [pass,location g,if_neg a]
  let i := place D N k
  have h (u : Nat) (v : Nat) (b : u+v≤27) :
      Center.Reverse.word (fun a => (pack D N x).right i a.toNat) (u:Int) v=
      Center.Reverse.word x ((date D N k:Int)+u) v := by
    induction v generalizing u with
    | zero => rfl
    | succ v ih =>
      rw [Center.Reverse.word,Center.Reverse.word,show (u:Int)+1=↑(u+1:Nat) by omega,
        ih _ (by omega)]
      have f : (pack D N x).right i u=x ((date D N k:Int)+u) := by
        simp only [pack,i,window g,start g,if_pos (by omega : u<27)]
      rw [Int.toNat_ofNat,f,show (date D N k:Int)+↑(u+1:Nat)=date D N k+u+1 by omega]
  have d := h 0 27 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at d
  rw [lit,lit,d]

theorem hits (b : Bool) (i t : Nat) :
    pass (panel D N) (pack D N (run (seed b) t)) i=true ↔
      b=true ∧ ∃k,t=date D N k ∧ i=place D N k := by
  constructor
  · intro h
    have e : i=place D N (zone D N i) := by
      by_cases e : i=place D N (zone D N i)
      · exact e
      rw [pass,panel,if_neg e,if_pos rfl] at h;contradiction
    rw [e,localWord g,read] at h
    exact ⟨h.1,_,by omega,e⟩
  rintro ⟨a,k,rfl,rfl⟩
  rw [localWord g,read]
  exact ⟨a,rfl⟩

theorem period (l : place D N 0≤i) (b : Bool) :
    let v := i+2*jump D
    size D N v=size D N i ∧ panel D N v=panel D N i ∧
      (pack D N (seed b)).right v=(pack D N (seed b)).right i := by
  have r := repeatField g i l
  have h : place D N 0≤i+jump D := by omega
  have s := repeatField g _ h
  dsimp only
  rw [show i+2*jump D=i+jump D+jump D by omega]
  refine ⟨s.1.trans r.1,s.2.trans r.2,?_⟩
  funext j
  have u : 26<base D N i := by
    have e := starts g
    have v := (coords g 0)
    have b : early 0=8 := rfl
    rw [entry g (assigned g l),inner]
    omega
  simp only [pack,s.1,r.1,expand g _ h,expand g i l]
  rw [exterior b _ (Or.inr (by omega)),exterior b _ (Or.inr (by omega))]
  unfold HiddenTile.lane
  have d : (↑(base D N i+pace D+pace D)+(j:Int)-1)%26=
      (↑(base D N i)+(j:Int)-1)%26 := by
    rw [show ↑(base D N i+pace D+pace D)+(j:Int)-1=
      ↑(base D N i)+(j:Int)-1+26*(5349*((D:Int)+1)) by unfold pace span;omega,
      Int.add_mul_emod_self_left]
  rw [d]

end Rule30.Penta.Mirror.Roll
