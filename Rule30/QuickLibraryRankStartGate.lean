import Rule30.QuickLibraryRankStart

/-!
First the entrance chooses C, then it chooses D. The first written bit
comes back to C as the other is read. The scratch receives their two
successive XOR contributions, then the two writes supply OR and NAND.
-/
namespace Rule30.Quick.Seven.Library.Rank.Start
open Braid Seal

def Pass (c d : Bool) (a b e f g h i k m : Quad) : Prop :=
  a.1.1=false ∧ a.1.2.1=c ∧ b.1=Seal.flip a.1 ∧ b.1.2.1=(!c) ∧
  e.2=(b.2 ^^ b.1.2.1) ∧
  f.1.1=true ∧ f.1.2.2=d ∧ g.1=Seal.flip f.1 ∧ g.1.2.2=(!d) ∧
  h.2=(g.2 ^^ g.1.2.2) ∧ h.1.2.1=b.1.2.1 ∧
  i.2=(h.2 ^^ h.1.2.1) ∧
  k=((true,b.1.2.1,g.1.2.2),true) ∧ m.2=(c && d)

def Show (x : Row) (c d : Bool) :=
  let atT := data x 4
  Pass c d (atT 78) (atT 142) (atT 160) (atT 654) (atT 718)
    (atT 736) (atT 740) (atT 758) (atT 759)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem check (c d : Bool) :
    let z := window c d
    Pass c d (grab z 78) (grab z 142) (grab z 160) (grab z 654) (grab z 718)
      (grab z 736) (grab z 740) (grab z 758) (grab z 759) := by
  dsimp only [Pass]
  cases c <;> decide +revert +kernel

variable {x : Row} {c d : Bool}

theorem Ready.showcase (g : Ready x c d) : Show x c d := by
  have h := check c d
  dsimp only at h
  rw [g.view 78 (by decide),g.view 142 (by decide),g.view 160 (by decide),
    g.view 654 (by decide),g.view 718 (by decide),g.view 736 (by decide),
    g.view 740 (by decide),g.view 758 (by decide),g.view 759 (by decide)] at h
  exact h

private theorem simple (x : Row) (t : Nat) : data x 4 t=
    ((moving x t 4,moving x t 3,moving x t 2),moving x t 1) := by
  unfold data Courier.atDate Seal.read
  rw [show (4:Int)-1=3 by decide,show (4:Int)-2=2 by decide,show (4:Int)-3=1 by decide]


theorem Ready.results (g : Ready x c d) : moving x 142 3=(!c) ∧ moving x 718 2=(!d) := by
  have z := g.showcase
  simp only [Show,Pass,simple] at z
  obtain ⟨_,_,_,a,_,_,_,_,b,_⟩ := z
  exact ⟨a,b⟩

theorem Ready.pair (g : Ready x c d) :
    Pair (moving x 758) 4 false (moving x 142 3) (moving x 718 2) ∧ moving x 758 1=true := by
  have z := g.showcase
  simp only [Show,Pass,simple] at z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := z
  have k := Prod.mk.inj h
  have l := Prod.mk.inj k.1
  have m := Prod.mk.inj l.2
  refine ⟨⟨?_,?_,by rw [l.1]; rfl⟩,k.2⟩
  · rw [show Seal.target 4 false=3 by decide,m.1]
  rw [show Seal.target 4 (!false)=2 by decide,m.2]

theorem Ready.half_adder (g : Ready x c d) :
    moving x 759 1=(c && d) ∧ moving x 760 1=(c ^^ d) := by
  have z := g.showcase
  simp only [Show,Pass,simple] at z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := z
  refine ⟨e,?_⟩
  have z := g.pair.1.add.2.2
  unfold scratch at z
  rw [show (4:Int)-3=1 by decide] at z
  rw [←moving_add,g.pair.2,g.results.1,g.results.2] at z
  rw [show 760=758+2 by rfl,z]
  cases c <;> cases d <;> rfl

end Rule30.Quick.Seven.Library.Rank.Start
