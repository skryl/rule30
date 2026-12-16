import Rule30.MovingReelBolts

/-! Every 73-site block of each temporal phase carries a reset
triple. A common western phase therefore determines the preceding
western phase without any assumptions on the eastern exterior. -/
namespace Rule30.MovingReel
open Routing.Sync (Mark slide Strip undo)

def silk (b : Bool) := if b then weft else fabric
def marker (b : Bool) (k : Fin 128) :=
  (((if b then marks1 else marks0) >>> (7*k.val)) % 128 : Nat)

set_option maxHeartbeats 4000000 in
private theorem hits : ∀ b : Bool, ∀ k : Fin 128,
    let i : Int := ↑(73*k.val+marker b k : Nat)
    let x := cloth (silk b)
    marker b k≤54 ∧ x i=false ∧ x (i+1)=true ∧ x (i+2)=false :=
  by decide +kernel

private theorem grid (r : Int) (l : 0≤r) (h : r<9346) :
    ∃ k : Fin 128, ∃ d : Int, 0≤d ∧ d≤74 ∧ (r+d)%9346=73*↑k.val := by
  by_cases g : r≤73*127
  · let k : Fin 128 := ⟨((r+72)/73).toNat,by omega⟩
    refine ⟨k,73*↑k.val-r,?_⟩
    unfold k
    dsimp
    omega
  exact ⟨0,9346-r,by change 0≤9346-r ∧ 9346-r≤74 ∧ (r+(9346-r))%9346=73*↑(0:Nat);omega⟩

theorem marked (b : Bool) (s i : Int) :
    ∃ j,i<j ∧ j≤i+129 ∧ Mark (fun a => cloth (silk b) (a+s)) j := by
  obtain ⟨k,d,l,g,h⟩ := grid ((i+s+1)%9346) (by omega) (by omega)
  obtain ⟨u,v⟩ := hits b k
  let j := i+1+d+↑(marker b k)
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_⟩
  unfold Mark
  dsimp only
  have a (p : Int) : cloth (silk b) (j+p+s)=cloth (silk b) (↑(73*k.val+marker b k:Nat)+p) := by
    unfold cloth j
    congr 2
    omega
  rw [show j+s=j+0+s by omega,a,a,a,Int.add_zero]
  exact v

def background := step (weave 444)

theorem phase (t : Nat) :
    ∃ b s, run (weave 444) t = fun i => cloth (silk b) (i+s) := by
  induction t with
  | zero => exact ⟨false,444,rfl⟩
  | succ t ih =>
    obtain ⟨b,s,h⟩ := ih
    have e (i : Int) :
        run (weave 444) (t+1) i=step (cloth (silk b)) (i+s) := by
      rw [run,h]
      simp only [step,show i-1+s=i+s-1 by omega,show i+1+s=i+s+1 by omega]
    cases b
    · refine ⟨true,s,?_⟩
      funext i
      rw [e,silk,if_neg (by decide),cloth.step1]
      rfl
    refine ⟨false,s-1334,?_⟩
    funext i
    rw [e,show silk true=weft by rfl,cloth.step2,show i+s-1334=i+(s-1334) by omega]
    rfl

theorem background.mark (t : Nat) (i : Int) :
    ∃ j,i<j ∧ j≤i+129 ∧ Mark (slide (run background t) 1) j := by
  obtain ⟨b,s,h⟩ := phase (1+(t+1))
  have g : slide (run background t) 1=fun i => cloth (silk b) (i+(1+s)) := by
    funext j
    rw [slide,show background=run (weave 444) 1 by rfl,←run_add,←run_add,h]
    change cloth (silk b) (j+↑(1:Nat)+s)=cloth (silk b) (j+(1+s))
    rw [show j+↑(1:Nat)+s=j+(1+s) by omega]
  rw [g]
  exact marked b _ _

theorem background.back {b : Int} {x : Row} {t : Nat}
    (h : ∀ i≤b,run x t i=run background t i) :
    ∀ i≤b-132*↑t,x i=background i := by
  induction t generalizing b with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [show b-132*↑(t+1:Nat)=b-132-132*↑t by omega]
    apply ih
    intro i l
    obtain ⟨j,u,v,g⟩ := background.mark t i
    have q (k : Int) (a : k<j+3) :
        slide (run x t) 1 k=slide (run background t) 1 k := by
      rw [slide,slide,←run_add,←run_add]
      exact h _ (by omega)
    have z : Strip (slide (run background t) 1) (slide (run x t) 1)
        (slide (run background t) 1) i (j+3) := ⟨q,fun k _ => q k⟩
    exact (undo z g (by omega)).same i u

end Rule30.MovingReel
