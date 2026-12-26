import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveTrace

/-! A path is checked by the guards it actually meets. The only
precondition on the final two western operands is that they are
cells of the same orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

attribute [local irreducible] cell

/-- The source o is handed off to o-1, without reading any
external instructions or changing any physical cells by hand. -/
structure Move (x : Row) (o : Int) (t s : Nat) : Prop where
  later : t<s
  blocked : ∀v : Nat,t≤v → v+1<s → cell x v (o+1)=true
  openAt : cell x (s-1) (o+1)=false
  handed : cell x s (o-1)=(cell x t (o-1) ^^ cell x t o)

variable {x : Row} {t s u p i k : Nat} {o : Int}

theorem Move.immediate (h : Move x o t s) :
    s=t+1 ↔ cell x t (o+1)=false := by
  constructor
  · intro e
    simpa [e] using h.openAt
  intro e
  have l := h.later
  by_cases z : t+1<s
  · have r := h.blocked t (Nat.le_refl _) z
    rw [e] at r
    contradiction
  omega

theorem Move.continue (h : Move x o (t+1) s)
    (g : cell x t (o+1)=true) : Move x o t s := by
  have l := h.later
  refine ⟨by omega,?_,h.openAt,?_⟩
  · intro v lo hi
    by_cases b : v=t
    · rwa [b]
    exact h.blocked v (by omega) hi
  rw [h.handed,update,update,show o-1+2=o+1 by omega,Int.sub_add_cancel,g,
    Bool.or_true,Bool.true_or,Bool.xor_true,Bool.xor_true]
  exact (show ∀a b : Bool,((!a) ^^ (!b))=(a ^^ b) by decide) _ _

theorem low (g : cell x t (o+1)=false) : Move x o t (t+1) := by
  refine ⟨Nat.lt_succ_self _,fun v a b => False.elim (by omega),g,?_⟩
  rw [update,show o-1+2=o+1 by omega,Int.sub_add_cancel,g,Bool.or_false]

def Checked (u k n : Nat) := (walk u (count u k n)).testBit k=false

theorem search (h : Suffix x t o u) (n : Nat) (e : Checked u k n) :
    Move x (o+↑k-1) t (t+(count u k n+1)) := by
  induction n generalizing u t with
  | zero =>
    rw [count]
    apply low
    rw [Int.sub_add_cancel,h]
    exact e
  | succ n ih =>
    unfold Checked at e
    rw [count] at e ⊢
    cases c : u.testBit k with
    | false =>
      rw [c,if_neg (by decide)] at e
      rw [if_neg (by decide)]
      apply low
      rw [Int.sub_add_cancel,h,c]
    | true =>
      rw [c,if_pos rfl] at e
      rw [if_pos rfl,show t+(count (hop u) k n+1+1)=t+1+(count (hop u) k n+1) by omega]
      apply Move.continue
      · apply ih h.one
        unfold Checked
        have z (a d : Nat) : walk a (d+1)=walk (hop a) d := by
          induction d with
          | zero => rfl
          | succ d hd => rw [walk,hd,walk]
        rwa [←z]
      rw [Int.sub_add_cancel,h,c]

def time (p u t i : Nat) := t+(stages p u i).2
def site (o : Int) (p i : Nat) := o+↑p-↑i

theorem track (h : Suffix x t o u) (p i : Nat) :
    Suffix x (time p u t i) o (stages p u i).1 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    simp only [time,stages]
    rw [←Nat.add_assoc]
    exact ih.after _

def valid (p u i : Nat) : Bool :=
  let v := (stages p u i).1
  !(walk v (count v (p+1-i) (i+1))).testBit (p+1-i)

theorem physical (h : Suffix x t o u) (l : i≤p+1) (v : valid p u i=true) :
    Move x (site o p i) (time p u t i) (time p u t (i+1)) := by
  have e : Checked (stages p u i).1 (p+1-i) (i+1) := by
    simpa [valid,Checked] using v
  have g := search (track h p i) (i+1) e
  rw [show o+↑(p+1-i:Nat)-1=site o p i by unfold site;omega] at g
  simpa only [time,stages,Nat.add_assoc] using g

theorem read (h : Suffix x t o u) (l : i≤p) :
    cell x (time p u t i) (site o p i)=(stages p u i).1.testBit (p-i) := by
  rw [show site o p i=o+↑(p-i:Nat) by unfold site;omega,track h]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
