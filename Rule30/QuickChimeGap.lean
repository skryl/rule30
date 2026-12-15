import Rule30.QuickChimeTaps

/-! Fifteen ways to place the start in the unknown gap. Each candidate
sample position admits a subset of these placements. The kernel checks
both that the subsets are valid and that any two have a common member.
No optimality claim about an unconstrained physical Rule 30 detector
is needed here. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def placement (j : Nat) := 27432+(((0xf1db86cd59ab3e74e1b2440686 : Nat) >>> (7*j))%128)
def representative (i : Nat) := if i<224 then 27432+i else 149173+(i-224)

private def compatible (i j : Nat) :=
  (0x3fe27f12fc83f8e3c687746ea41c7ab8e5f1abe2a3c477849ee8cd3aba1d33b4e722cb6789470dddf48b345651ac9c588caf2b50da8bbcd19991f31ae4a948ce8ae303d1f523e367822eca1d45b98e7260e2c9b262d515986a8854a928ea4c1c8b31135223742d883fcfa09e8a2d564c8892891d51c3e2fb05c50a2909e00f341c901ff : Nat).testBit (15*i+j)

private def classOf (i : Nat) := ((0x63800006000001c000231c0420744b10bc742df86068961362ec7ad080d12726cddb536500a24ee0c9f3458a01066d62548d021102aa0962e90484222549a505d28904485085e6132e280899e56706a62c502b684e51b00281f0c6cfdc9d20041bd182df860a8962178e85bf0c0d12c26c5d8f5a101a24e4d9bb6a6ca01449dc193e68b14020cdac4a91a0422055412c5d20908444a934a0b9564096346ed1d91802961f7e7c2c3082860c126c089611050a148608a083454502040830604081060c0820204001020008100000000000000 : Nat) >>> (7*i))%128

private theorem range : ∀j : Fin 15,27432≤placement j.val ∧ placement j.val≤27502 := by
  decide +kernel

private theorem legitimate : ∀i : Fin 268,classOf i.val<70 ∧
    ∀j : Fin 15,compatible (classOf i.val) j.val=true →
      ¬conflict (representative i.val) (placement j.val) := by
  decide +kernel

private theorem common : ∀u v : Fin 70, ¬∀j : Fin 15,compatible u.val j.val=true →
    compatible v.val j.val=true → False := by
  decide +kernel


private theorem normalize (i : Nat) (a : 27432≤i) (h : i<149217) :
    ∃u : Fin 268,∀d,27432≤d → d≤27502 →
      conflict i d → conflict (representative u.val) d := by
  by_cases l : i<27656
  · refine ⟨⟨i-27432,by omega⟩,?_⟩
    dsimp only
    rw [show representative (i-27432)=i by rw [representative,if_pos (by omega)];omega]
    exact fun _ _ _ m => m
  by_cases g : 149173≤i
  · refine ⟨⟨224+(i-149173),by omega⟩,?_⟩
    dsimp only
    rw [show representative (224+(i-149173))=i by rw [representative,if_neg (by omega)];omega]
    exact fun _ _ _ m => m
  let j := 123+(i-27555)%101
  have b : 123≤j ∧ j<224 := by unfold j;omega
  have e : (27432+j)%101=i%101 := by unfold j;omega
  refine ⟨⟨j,by omega⟩,?_⟩

  intro d _ _
  rintro ⟨_,_,m⟩
  dsimp only
  rw [representative,if_pos b.2]
  refine ⟨by omega,by omega,?_⟩
  rw [value,if_pos (by omega),tail _ _ (by omega),tail _ _ (by omega),
    tone,tone,show (48+(27432+j))%101=(48+i)%101 by omega,
    show (27432+j-d)%101=(i-d)%101 by omega]
  rw [value,if_pos (by omega),tail _ _ (by omega),tail _ _ (by omega),tone,tone] at m
  exact m

theorem avoid {i j : Nat} (a : 27432≤i) (b : i<149217) (c : 27432≤j) (d : j<149217) :
    ∃k,27432≤k ∧ k≤27502 ∧ ¬conflict i k ∧ ¬conflict j k := by
  obtain ⟨u,p⟩ := normalize _ a b
  obtain ⟨v,q⟩ := normalize _ c d
  obtain ⟨hu,x⟩ := legitimate u
  obtain ⟨hv,y⟩ := legitimate v
  apply Classical.byContradiction
  intro bad
  apply common ⟨_,hu⟩ ⟨_,hv⟩
  intro z m n
  have r := range z
  exact bad ⟨_,r.1,r.2,fun g => x z m (p _ r.1 r.2 g),fun g => y z n (q _ r.1 r.2 g)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
