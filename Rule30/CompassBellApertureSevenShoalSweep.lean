import Rule30.CompassBellApertureSevenShoalPath
import Rule30.WatchRanks

/-!
On the stock-free alternating 5,3 loop a ticket is unavoidable in
the first 27 ticks. This is uniform over every eastern word, before
any determination of whether a hit will ever occur.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal

def Eligible (x : Nat) (s : List Nat) := x%64∈s

def Check (p : Nat) (u v : List Nat) :=
  ∀ a∈u,∀ b : Fin (2^(p+1)),let z := act p (a+64*b.val)
    z%4=2 → z%64∈v

theorem Check.step {x p : Nat} {u v : List Nat} (a : Check p u v) (b : Eligible x u)
    (c : act p x%4=2) : Eligible (act p x) v := by
  have f : 0<2^(p+1) := Nat.two_pow_pos _
  have e := a _ b ⟨x/64%2^(p+1),Nat.mod_lt _ f⟩
  dsimp only at e
  have j : x%64+64*(x/64%2^(p+1))=x%2^(6+p+1) := by
    rw [Nat.add_assoc,Nat.pow_add 2 6,Nat.mod_mul]
  rw [j] at e
  have z : act p x%64=act p (x%2^(6+p+1))%64 :=
    (act_match (n:=6) p (Watched.initial x (6+p+1))).clip
  unfold Eligible
  rw [z]
  exact e (by omega)

def stage0 := [2,6,10,14,18,22,26,30,34,38,42,46,50,54,58,62]
def stage2 := [2,14,26,34,50]
def stage3 := [2,30,34,42,58,62]
def stage4 := [14]

private theorem c12 : Check 3 stage0 stage2 := by unfold Check;decide +kernel
private theorem c23 : Check 5 stage2 stage3 := by unfold Check;decide +kernel
private theorem c34 : Check 3 stage3 stage4 := by unfold Check;decide +kernel
private theorem c45 : Check 5 stage4 [] := by unfold Check;decide +kernel

theorem starting {x : Nat} (h : x%4=2) : Eligible x stage0 := by
  unfold Eligible
  have b : ∀ i : Fin 64,i.val%4=2 → i.val∈stage0 := by decide +kernel
  exact b ⟨x%64,by omega⟩ (by simp;omega)

theorem skip {s : Row} {i : Nat} {cs : List Nat} {x : Nat}
    (u : run s i=launch cs x) (a : ¬requestAt (run s i)=true) :
    x%4=2 ∧ run s (i+(focus cs+1))=launch (rest cs) (act (focus cs) x) := by
  rw [u,requestAt,launch,expose,Control.center,Control.edge,show (2:Int)=1+↑(1:Nat) by decide,
    Control.right] at a
  change ¬(!false && (x.testBit 0 || !x.testBit 1))=true at a
  simp at a
  refine ⟨?_,?_⟩
  · have f := ((Watched.initial x 2) 1 (by decide)).symm.trans a.2
    rcases (show x%4=0 ∨ x%4=2 by omega) with g|g
    · rw [show x%2^2=0 from g] at f;contradiction
    exact g
  rw [run_add,u,(jump _ _ (by simpa using a.1)).eq]

theorem automatic (x : Nat) : ∃ i<27,requestAt (run (launch [] x) i)=true := by
  apply Classical.byContradiction
  intro z
  have miss (i : Nat) (a : i<27) : ¬requestAt (run (launch [] x) i)=true := fun b => z ⟨i,a,b⟩
  obtain ⟨_,p⟩ := skip (x:=x) (cs:=[]) rfl (miss 0 (by decide))
  obtain ⟨u1,p⟩ := skip p (miss 6 (by decide))
  obtain ⟨u2,p⟩ := skip p (miss 10 (by decide))
  obtain ⟨u3,p⟩ := skip p (miss 16 (by decide))
  obtain ⟨u4,p⟩ := skip p (miss 20 (by decide))
  obtain ⟨u5,_⟩ := skip p (miss 26 (by decide))
  have e := c45.step (c34.step (c23.step (c12.step (starting u1) u2) u3) u4) u5
  exact List.not_mem_nil e

end Rule30.Watched.Control.Seven.Edge.Shoal
