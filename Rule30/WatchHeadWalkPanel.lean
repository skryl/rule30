import Rule30.WatchHeadWalkBridge

/-!
The first nine cells below the source form a 32-block register.
Each microstep below uses the ordinary Rule 30 local rule on a
packed cone with all 48 cells needed on the right. The panel table
is verified at every residue and used inductively.
-/
namespace Rule30.HeadWalk
open Packet (Has agree evolve)
open Plan.Packed (join)
open Quad.Glider (after)
open HeadContact (Train Clear)

def panel (i : Nat) : Nat :=
  (0xd6117a030c29a7cc07d590bac37c01bfc003d791fa433c31abc804d4103a834c19b3c400
    >>> (9*(i%32))) &&& 511

def ready (x : Row) := Has x 0 48 head

theorem ready_all (t : Nat) : ready (train.phase t) := by
  intro j a
  rw [train.reset _ _ (by change 0≤(0:Int)+↑j;omega)]
  exact prefix_bits _ (by omega)

theorem check (i : Nat) :
    agree 9 (evolve (join 1 9 (panel i) head) 24) (panel (i+1))=true := by
  have g : ∀ j : Fin 32,
      agree 9 (evolve (join 1 9 (panel j.val) head) 24) (panel (j.val+1))=true :=
    by decide +kernel
  have e := g ⟨i%32,by omega⟩
  simp only [panel,Nat.mod_mod,show (i%32+1)%32=(i+1)%32 by omega] at *
  exact e

theorem panel_all (t : Nat) : Has (train.phase t) (-9) 9 (panel t) := by
  induction t with
  | zero =>
    rw [train.zero]
    intro j a
    rw [train.start.2 _ (by change -9+↑j<(0:Int);omega),show panel 0=0 by decide]
    simp
  | succ t ih =>
    rw [train.phase_add,Nat.mul_one]
    have g := ih.append (ready_all t)
    exact (after g 24 (m:=9) (by decide)).replace (Nat.le_refl _) (check t)

theorem panel_at (t j : Nat) (p : 1≤j) (a : j≤9) :
    train.phase t (-↑j)=(panel t).testBit (9-j) := by
  have e := panel_all t (9-j) (by omega)
  rw [show -9+↑(9-j:Nat)= -↑j by omega] at e
  exact e.symm

private theorem distance (i d : Nat) (p : 0<d) (a : d≤9)
    (v : (panel (2^i)).testBit (9-d)=true)
    (z : ∀ j : Fin 10,0<j.val → j.val<d → (panel (2^i)).testBit (9-j.val)=false) :
    train.distance i=d := by
  have s := train.value i 1
  have w := train.clear i 1
  rw [Nat.mul_one,Train.ray,show train.site=0 by rfl,Int.zero_sub] at s
  rw [Nat.mul_one,show train.site=0 by rfl] at w
  have g := (train.bounds i).1
  by_cases h : train.distance i<d
  · rw [panel_at _ _ (by omega) (by omega),z ⟨_,by omega⟩ (by dsimp;omega)
      (by dsimp;omega)] at s
    contradiction
  by_cases r : d<train.distance i
  · have u := w (-↑d) (by omega) (by omega)
    rw [panel_at _ _ p a,v] at u;contradiction
  omega

theorem taps : train.distance 0=1 ∧ train.distance 1=3 ∧
    train.distance 2=4 ∧ train.distance 3=7 ∧ train.distance 4=8 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply distance <;> decide +kernel

theorem polarities : ref 0 1=true ∧ ref 0 3=false ∧ ref 1 1=false ∧ ref 1 3=true := by
  have a : train.ray 2= -↑(4:Nat) := by
    rw [Train.ray,taps.2.2.1];rfl
  have b : train.ray 4= -↑(8:Nat) := by
    rw [Train.ray,taps.2.2.2.2];rfl
  have p (d : Nat) : ref 0 d=(panel d).testBit (9-4) := by
    change train.phase (1*d) (train.ray 2)=_
    rw [Nat.one_mul,a,panel_at _ _ (by decide) (by decide)]
  have q (d : Nat) : ref 1 d=(panel (4*d)).testBit (9-8) := by
    change train.phase (4*d) (train.ray 4)=_
    rw [b,panel_at _ _ (by decide) (by decide)]
  rw [p,p,q,q];decide +kernel

theorem modes : mode 0=true ∧ mode 1=true := by
  rw [mode,mode,polarities.1,polarities.2.1,polarities.2.2.1,polarities.2.2.2]
  decide

theorem direct (x : Row) :
    bank x 0 false=x (-4) ∧ bank x 1 false=x (-8) := by
  have a : train.ray 2= -4 := by rw [Train.ray,taps.2.2.1];rfl
  have b : train.ray 4= -8 := by rw [Train.ray,taps.2.2.2.2];rfl
  simp only [bank,wire,tag,polarities.2.1,polarities.2.2.2,
    show 2*0+2=2 by decide,show 2*1+2=4 by decide,a,b,owner,
    Bool.false_eq_true,if_false]
  cases x (-4) <;> cases x (-8) <;> decide

end Rule30.HeadWalk
