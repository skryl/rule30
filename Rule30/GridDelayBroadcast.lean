import Rule30.GridDelayGrowing

/-!
Single-site sensitivity at actual return instants. Choose any finite
prefix of the second register. Infinitely many arithmetic returns
clear the whole intervening strip. Flipping just one source at such
an instant reaches each chosen lower target at the earliest possible
tick. This diagnostic is distinct from the autonomous block action.
-/
namespace Rule30.Grid.DelayWord.Broadcast
open Increment (Digit)
open Supply (row time)
open Return (period address)
open Ruler (frame)

def delay (i j : Int) := (i-j+1).toNat/2

theorem pair {x : Row} {i : Int} (e : Center.Edge x i) (t : Nat) (p : 0<t) :
    frame x t (i-2*↑t)=true ∧ frame x t (i-2*↑t+1)=true := by
  constructor
  · rw [frame,show i-2*↑t+↑t=i-↑t by omega]
    exact (e.after t).1
  obtain ⟨m,g⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  subst t
  rw [frame,run,step,show i-2*↑(m+1:Nat)+1+↑(m+1:Nat)=i-↑m by omega,
    (e.after m).1,(e.after m).2 _ (by omega)]
  simp [localRule]

def Hit (x : Row) (i j : Int) :=
  let t := delay i j
  let y := replace x i true
  (∀ s<t,frame y s j=frame x s j) ∧ frame x t j=false ∧ frame y t j=true

theorem single {x : Row} {i j : Int} (l : j<i)
    (quiet : ∀ r,j≤r → r≤i+1 → x r=false) : Hit x i j := by
  let t := delay i j
  let z := fun k : Int => decide (k=i)
  have p : 0<t := by unfold t delay;omega
  have east : j+2*↑t≤i+1 := by unfold t delay;omega
  have a : Center.Edge z i := by
    refine ⟨decide_eq_true rfl,?_⟩
    intro k h
    exact decide_eq_false (by omega)
  have d := pair a t p
  have seen : frame (replace x i true) t j=frame z t j := by
    apply light_cone
    intro k h u
    by_cases b : k=i
    · simp [z,replace,b]
    simp [z,b,replace,quiet k (by omega) (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro m h
    apply light_cone
    intro k _ u
    rw [replace,if_neg (by unfold delay at h;omega)]
  · have a0 : frame x t j=frame (fun _ => false) t j := by
      apply light_cone
      intro k b c
      exact quiet _ (by omega) (by omega)
    have all (n : Nat) (r : Int) : frame (fun _ => false) n r=false := by
      induction n generalizing r with
      | zero => rw [Ruler.origin]
      | succ n ih => rw [HiddenTile.advance,ih,ih,ih];rfl
    exact a0.trans (all _ _)
  apply seen.trans
  rcases show j=i-2*↑t ∨ j=i-2*↑t+1 by unfold t delay;omega with b|b
  · exact b.symm ▸ d.1
  exact b.symm ▸ d.2

theorem clear (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit)
    (b m : Nat) :
    let y := row x u v k a
    let p := period u v k n
    let r := address y p
    let t := time x u v k+9+p*2^(b+1)*m
    ∀ j,r b≤j → j≤r 0+1 → frame y t j=false := by
  let y := row x u v k a
  let p := period u v k n
  let r := address y p
  have h := Return.taps x u v e k n a
  have c : r 0< -↑(Return.depth u v k n)-↑(0:Nat) := (Return.far x u v e k n a 0).2
  have d : r (b+1)<r b := h.lower b
  have f : Center.Edge y (-6) := Supply.edge _ _
  have g := Return.sufficient x u v e k
  unfold Return.depth at c
  dsimp only
  intro j l o
  change r b≤j at l
  change j≤r 0+1 at o
  exact (h.right (b+1) (time x u v k+9) m (j:=j) (by change r (b+1)<j;omega)).trans
    ((f.after _).2 _ (by omega))

/-- The one diagnostic edit is shared by every target named here.
All unedited samples are at genuine repeated output dates. -/
theorem many (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit)
    (b m : Nat) :
    let y := row x u v k a
    let p := period u v k n
    let r := address y p
    let t := time x u v k+9+p*2^(b+1)*m
    ∀ i j,i<j → j≤b → Hit (frame y t) (r i) (r j) := by
  have h := Return.taps x u v e k n a
  dsimp only
  intro i j l g
  have c := h.upper i
  have d : address (row x u v k a) (period u v k n) b≤
      address (row x u v k a) (period u v k n) j := by
    by_cases q : j=b
    · rw [q];exact Int.le_refl _
    exact Int.le_of_lt (h.earlier (by omega))
  apply single (h.earlier l)
  intro r0 q z
  exact clear x u v e k n a b m _ (by omega) (by omega)

end Rule30.Grid.DelayWord.Broadcast
