import Rule30.TagRelayApexTagShort

/-! Ten consecutive readings cannot distinguish any member of the dictionary from the orbit of 011 by occurrence on this column. -/
namespace Rule30.TagRelay.Apex.Tag.Short
open HiddenTile
open Holly.Home.Sixteen (Nibble Ready)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open ForwardLoom.Braid.Bell110Dock.Cert (fenced fence probe)
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

variable {x v : Row} {i : Nibble}

theorem live (n : Nat) : reaches 3 n≠[] := by
  rw [ne_eq,←empty]
  have c := cycle 3 (by decide) (n/3)
  have a : ∀m : Nat,m%3=0 → move m=move 0 ∧ move (m+1)=move 1 := by
    intro m l
    unfold move program step
    rw [l,show (m+1)%3=1 by omega]
    exact ⟨rfl,rfl⟩
  have u := a (3*(n/3)) (by omega)
  rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 by omega) with r|r|r
  · rw [r,c];decide
  · rw [r,next,u.1,c];decide
  · rw [r,next,next,u.2,u.1,c];decide

private def index (k : Nat) := [15567,16628,16171,15346,14408,14407,14406,14405,16334,15177][k]!

private theorem copies : ∀k j : Fin 10,14275≤index k.val ∧ index k.val+j.val<17380 ∧
    Fixed.tone 5 (2115-k.val+j.val)=passage false (index k.val+j.val) := by decide +kernel

theorem minimal (g : Prepared x i) (h : Prepared v 3) (t : Nat) :
    ∃u,∀j : Nat,j<10 → run x (t+j) sensor=run v (u+j) sensor := by
  by_cases e : ∃n,t≤visit*n+2115 ∧ visit*n+2115<t+10 ∧ reaches i n=[]
  · obtain ⟨n,l,r,p⟩ := e
    let k := visit*n+2115-t
    refine ⟨index k,?_⟩
    intro j d
    have w := copies ⟨k,by unfold k;omega⟩ ⟨j,d⟩
    dsimp only at w
    have a : With (run x (visit*n)) 5 n := by
      have z := ready g n
      rwa [(empty i n).mpr p] at z
    have b : With v 3 0 := ready h 0
    have c : With (run v 17380) (move 0 3) 1 := ready h 1
    have z := late b c (t:=index k+j) (by omega) (by omega)
    rw [show t+j=visit*n+(2115-k+j) by unfold k;omega,run_add,earlyRead a (by omega),z]
    exact w.2.2
  refine ⟨t,?_⟩
  intro j d
  apply Classical.byContradiction
  intro u
  obtain ⟨n,a,b⟩ := (Tag.trace g h _).mp u
  exact e ⟨n,by omega,by omega,b.mpr (live n)⟩

end Rule30.TagRelay.Apex.Tag.Short
