import Rule30.GridDelayFiveErase

/-!
A genuine generated stripe. At a chosen depth every preparation is
part of the original orbit. Either boundary bit occurs together with
every finite assignment on deeper taps. The observation of those taps
can be before, during or after the subsequent burst.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

theorem restored {t : Nat} {i : Int} (h : armed (frame seed (t+8)) i) :
    ∀ r>i,frame seed t r=prior r := by
  have a : mark (frame seed t) := (marker _).mpr (by have := (marker _).mp h.1;omega)
  have w : ∀ r>3,frame seed t r=prior r := fun r l =>
    (header t a r (by omega)).trans ((start.2 _ l).trans (prior_blank _ l).symm)
  intro r l
  by_cases eq : frame seed t=prior
  · rw [eq]
  obtain ⟨j,p⟩ := exists_rightmost eq w
  have g := Ruler.front p 8
  rw [←Ruler.add,prior_reset] at g
  by_cases b : j≤i
  · exact p.2 _ (by omega)
  by_cases z : j< -1
  · exact False.elim (g.1 ((h.2 _ (by omega) z).trans (edge.2 _ z).symm))
  exact False.elim (g.1 (header _ h.1 _ (by omega)))

def before (j : Nat) := period j-8
def stage (j m : Nat) := frame seed (before j+period j*m)

theorem ready_again (j m : Nat) :
    frame (stage j m) 8=epoch j (m+1) := by
  have p : 8≤period j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change frame (frame seed (before j+period j*m)) 8=frame seed (period j*(m+1))
  rw [←Ruler.add,Nat.mul_succ,before]
  rw [show period j-8+period j*m+8=period j*m+period j by omega]

theorem pattern (j m : Nat) : mark (stage j m) ∧ ∀ r>tap j,stage j m r=prior r := by
  have g : armed (frame (stage j m) 8) (tap j) := by
    rw [ready_again]
    exact live _ _
  rw [stage,←Ruler.add] at g
  exact ⟨(marker _).mpr (by have := (marker _).mp g.1;omega),restored g⟩

structure Activation (x : Row) (j n : Nat) (d : Bool) : Prop where
  marker_now : mark x
  above : ∀ r>tap j,x r=prior r
  bit : x (tap j)=(d ^^ stripe (tap j))
  strip : prepared x (tap j) n
  pulse : fresh x (tap j) n
  ready : armed (frame x 8) (tap j)
  command : frame x 8 (tap j)=d

theorem activates (j n m : Nat) (l : tap j+16+4*↑n< -20) (d : Bool)
    (c : stage j m (tap j)=(d ^^ stripe (tap j))) :
    Activation (stage j m) j n d := by
  obtain ⟨a,b⟩ := pattern j m
  have e : prepared (stage j m) (tap j) n := by
    intro r p q
    rw [b r p,prior,if_pos (by omega)]
  have g := action e
  refine ⟨a,b,c,e,g,by rw [ready_again];exact live _ _,?_⟩
  rw [g.2.1,c]
  exact (show ∀ a b : Bool,(a ^^ b ^^ b)=a by decide) _ _

/-- One and the same seed works for all choices of j, n, b, delay,
command and word. The required starting occurrence may vary. -/
theorem generate_at (j n b delay : Nat) (l : tap j+16+4*↑n< -20) (d : Bool) (w : Nat → Bool) :
    ∃ q<2^(b+1),∀ m,
      let x := stage j (q+2^(b+1)*m)
      Activation x j n d ∧ ∀ k<b,frame x delay (tap (j+(k+1)))=w k := by
  let y := prior
  let i := tap j
  let c := (d ^^ stripe i ^^ frame y delay i ^^ y i)
  obtain ⟨q,p,u⟩ := Ladder.exhaustive rays j (before j+delay) (b+1)
    (fun k => if k=0 then c else w (k-1))
  refine ⟨q,p,?_⟩
  intro m
  let a := q+2^(b+1)*m
  have e : Ladder.phase seed 8 j (before j+delay) a=frame (stage j a) delay := by
    rw [Ladder.phase,Ladder.delay,stage,←Ruler.add,period]
    rw [show before j+delay+8*2^j*a=before j+8*2^j*a+delay by omega]
  have f (s : Nat) (h : s<b+1) :
      frame (stage j a) delay (tap (j+s))=if s=0 then c else w (s-1) := by
    rw [←e]
    exact u m s h
  constructor
  · apply activates _ _ _ l
    have v := f 0 (by omega)
    rw [if_pos rfl,Nat.add_zero,Ladder.toggle (pattern j a).2] at v
    exact (show ∀ b x y z : Bool,(b ^^ y ^^ z)=(x ^^ y ^^ z) → b=x by decide) _ _ _ _ v
  intro k h
  simpa only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] using f (k+1) (by omega)

theorem generate (j n b delay : Nat) (l : 34+4*n≤j) (d : Bool) (w : Nat → Bool) :
    ∃ q<2^(b+1),∀ m,
      let x := stage j (q+2^(b+1)*m)
      Activation x j n d ∧ ∀ k<b,frame x delay (tap (j+(k+1)))=w k :=
  generate_at j n b delay (by have := (depth j).2;omega) d w

theorem Activation.detects {x : Row} {j n : Nat} {d : Bool} (h : Activation x j n d) :
    active (frame x 8) (tap j) ↔ d=true := by
  rw [active,h.command]
  exact ⟨fun v => v.2.2,fun v => ⟨h.ready,by have := (depth j).2;omega,v⟩⟩

theorem survives {x y : Row} {j n : Nat} {d : Bool} (a : Activation x j n d)
    (b : Activation y j n d) {r : Int} (f : x r≠y r) :
    ∃ i,r≤i ∧ i<tap j ∧ ∀ t,Rightmost (frame x t) (frame y t) i := by
  have h : ∀ k>tap j,x k=y k := fun k l => (a.above k l).trans (b.above k l).symm
  obtain ⟨i,p⟩ := exists_rightmost (fun g => f (congrFun g _)) h
  have q : ¬i<r := fun s => f (p.2 _ s)
  have z : ¬tap j<i := fun s => p.1 (h _ s)
  have k : i≠tap j := fun s => p.1 (by rw [s,a.bit,b.bit])
  exact ⟨i,by omega,by omega,Ruler.front p⟩

end Rule30.Grid.DelayWord.Five
