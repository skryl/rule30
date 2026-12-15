import Rule30.DoubleRelaySlopeInput

/-!
The extra INCY and the extra pair of DECY instructions have raw
enables at their actual body positions. No count is needed to
identify these two optional pulse sites.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Wire (At Tape flow site)
open Frame (Role)

def pulse (x : Row) (s : Int) (i : Nat) := run x (78+13*i) (s-54-9*↑i)
def dates (rs : List Item) := (List.range rs.length).map fun i => 78+13*slot rs.length i
def includeIf (b : Bool) (t : Nat) := if b then [t] else []
def firstPair (x : Row) (s : Int) :=
  [78,91]++includeIf (pulse x s 2) 104++includeIf (pulse x s 3) 117++[130]
def secondPair (x : Row) (s : Int) := [78,91]++includeIf (pulse x s 2) 104++[117,130]
def dynamic (r : Role) := r=.debit true ∨ r=.credit true ∨ r=.last

variable {m : Nat} {x : Row} {q : Bool} {r : Role} {p : List Role}

theorem taps (h : At m x (Frame.deck (r::p)) q) (e : dynamic r) :
    let s := site m (Frame.deck (r::p)).length
    pulse x s 2=q ∧ pulse x s 3=q := by
  have a := h
  rw [Frame.expansion] at a
  have g := consume a
  rw [Frame.transparent _ q,show r.tagged.length=6 by rfl] at g
  have f : ∃ ds : Tape, r.token.tape=0::0::0::ds := by
    rcases e with rfl|rfl|rfl
    · exact ⟨[0,0],rfl⟩
    · exact ⟨[2,2],rfl⟩
    exact ⟨[2,2],rfl⟩
  obtain ⟨ds,z⟩ := f
  have v := Frame.expansion r p
  rw [z] at v g
  simp only [List.cons_append] at g
  have u := g.copy.copy.bit
  have w := g.copy.copy.copy.bit
  rw [←run_add,←run_add] at u
  rw [←run_add,←run_add,←run_add] at w
  rw [v]
  simp only [List.length_append,show r.tagged.length=6 by rfl,List.length_cons] at u w ⊢
  dsimp only [pulse]
  constructor
  · rw [←u]
    apply congrArg (run x 104)
    unfold site Window.center
    omega
  rw [←w]
  apply congrArg (run x 117)
  unfold site Window.center
  omega

theorem debitSlots (h : At m x (Frame.deck (.debit true::p)) q) :
    let s := site m (Frame.deck (.debit true::p)).length
    dates (say x s)=firstPair x s ∧
    (say x s).length=3+(pulse x s 2).toNat+(pulse x s 3).toNat := by
  have a := taps h (.inl rfl)
  dsimp only [firstPair]
  rw [(passive h).2,a.1,a.2]
  cases q <;> exact ⟨rfl,rfl⟩

theorem creditSlots (h : At m x (Frame.deck (r::p)) q) (g : r=.credit true ∨ r=.last) :
    let s := site m (Frame.deck (r::p)).length
    dates (say x s)=secondPair x s ∧ (say x s).length=4+(pulse x s 2).toNat := by
  have a := taps h (.inr g)
  dsimp only [secondPair]
  rw [(passive h).2,a.1]
  rcases g with rfl|rfl <;> cases q <;> exact ⟨rfl,rfl⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
