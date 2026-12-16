import Rule30.DoubleRelayBobbinTrackPostFlashRank

/-! Twenty-two ticks trim boundary effects. The two middle
windows eleven ticks apart have the same western four cells.
This implication needs no assumption about the input row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash
open Rank
open Center (word_bit)
open ForwardLoom.Echo (reading)
set_option Elab.async false

def Silent (x : Row) (u v : Nat) := ∀t,u≤t → t≤v → alarm (run x t)=false
variable {x : Row} {u v t k : Nat}

theorem depth (h : Silent x u v) (a : k≤11) (l : u+k≤t) (r : t+k≤v) :
    k+1≤rank (block x t) := by
  induction k generalizing t with
  | zero =>
    apply (Rank.init x t).1
    rw [block,word_bit _ _ (show 0<9 by decide),word_bit _ _ (show 1<9 by decide),
      word_bit _ _ (show 3<9 by decide),word_bit _ _ (show 7<9 by decide)]
    exact h t l r
  | succ k ih =>
    have here := ih (t:=t) (by omega) (by omega) (by omega)
    by_cases b : rank (block x t)<12
    · by_cases p : state (block x t)=0
      · have left := ih (t:=t-1) (by omega) (by omega) (by omega)
        have e := Rank.next x (t-1)
        rw [Nat.sub_add_cancel (by omega)] at e
        have := e.2.1 (by omega) b p
        omega
      have right := ih (t:=t+1) (by omega) (by omega) (by omega)
      have := (Rank.next x t).1 (by omega) b (by omega)
      omega
    omega

theorem locked (h : Silent x u v) (l : u+11≤t) (r : t+k+11≤v) :
    state (block x (t+k))=jump (state (block x t)) k := by
  induction k with
  | zero =>
    have := ((Rank.init x t).2 (depth h (Nat.le_refl 11) l r)).1
    rw [Nat.add_zero,jump]
    split <;> omega
  | succ k ih =>
    have e := (Rank.next x (t+k)).2.2 (depth h (Nat.le_refl 11) (by omega) (by omega))
      (depth h (Nat.le_refl 11) (by omega) (by omega))
    rw [Nat.add_succ,e,ih (by omega)]
    unfold jump
    split <;> split <;> omega

theorem repeat_pair (h : Silent x u v) (l : u+11≤t) (r : t+22≤v) :
    reading x (-3) t=reading x (-3) (t+11) := by
  have c := (Rank.init x t).2 (depth h (Nat.le_refl 11) l (by omega))
  have d := (Rank.init x (t+11)).2 (depth h (Nat.le_refl 11) (by omega) (by omega))
  have p := locked h l (k:=11) (by omega)
  have g : jump (state (block x t)) 11=state (block x t) := by
    have := c.1
    unfold jump
    split <;> omega
  have eq : block x t % 2^4=block x (t+11) % 2^4 := by
    rw [show 2^4=16 by decide,c.2,d.2,p,g]
  have y (i : Nat) (a : i<4) :
      run x t (-5+↑i)=run x (t+11) (-5+↑i) := by
    have f := congrArg (fun z => z.testBit i) eq
    dsimp only [block] at f
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,
      word_bit _ _ (show i<9 by omega)] using f
  exact Prod.ext (y 2 (by decide)) (y 3 (by decide))

theorem nearby (q : reading x (-3) (u+11+k)≠reading x (-3) (u+22+k)) :
    ∃t,u≤t ∧ t≤u+33+k ∧ alarm (run x t)=true := by
  apply Classical.byContradiction
  intro no
  have h : Silent x u (u+33+k) := fun j a b =>
    Bool.eq_false_iff.mpr (fun w => no ⟨j,a,b,w⟩)
  apply q
  rw [show u+22+k=u+11+k+11 by omega]
  exact repeat_pair h (by omega) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash
