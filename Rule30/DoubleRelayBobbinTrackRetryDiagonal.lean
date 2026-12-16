import Rule30.DoubleRelayBobbinTrackRetryWest
import Rule30.TrackWestGap

/-! At the third strobe unit a maximal uninterrupted run of diagonal
highs recognizes the empty head. A high alias on the opening tick
must fail before the end of the run. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open TrackSignal.West (Gap carry)
open Queue (Panel)
set_option Elab.async false

def Holds (x : Row) (i : Int) (n : Nat) :=
  ∀k,k≤n → Ruler.frame x k i=true

private theorem left {x : Row} {i : Int} (a : Ruler.frame x 1 i=x i) :
    x (i+1)=false ∧ x (i+2)=false := by
  change localRule (x (i+1-1)) (x (i+1)) (x (i+1+1))=x i at a
  rw [Int.add_sub_cancel,show i+1+1=i+2 by omega] at a
  cases e : x i <;> cases f : x (i+1) <;> cases g : x (i+2) <;>
    simp [localRule,e,f,g] at a ⊢

private theorem widen {x : Row} {i : Int} {n : Nat}
    (a : Ruler.frame x 1 i=x i) (h : Gap (Ruler.frame x 1) i (2*n)) :
    Gap x i (2*(n+1)) := by
  induction n with
  | zero =>
    intro z l r
    have e : z=i+1 ∨ z=i+2 := by omega
    rcases e with rfl|rfl
    · exact (left a).1
    exact (left a).2
  | succ n ih =>
    have b := ih (fun z l r => h z l (by omega))
    let s := i+↑(2*(n+1):Nat)
    have z := left ((h s (by unfold s;omega) (by unfold s;omega)).trans
      (b s (by unfold s;omega) (by unfold s;omega)).symm)
    intro j l r
    by_cases t : j≤s
    · exact b j l t
    have e : j=s+1 ∨ j=s+2 := by unfold s at *;omega
    rcases e with rfl|rfl
    · exact z.1
    exact z.2

theorem holds_iff (x : Row) (i : Int) (n : Nat) :
    Holds x i n ↔ x i=true ∧ Gap x i (2*n) := by
  constructor
  · intro h
    have p := h 0 (Nat.zero_le _)
    rw [Ruler.origin] at p
    refine ⟨p,?_⟩
    clear p
    induction n generalizing x with
    | zero => intro z l r;omega
    | succ n ih =>
      have a := h 0 (Nat.zero_le _)
      rw [Ruler.origin] at a
      refine widen ((h 1 (by omega)).trans a.symm) (ih _ ?_)
      intro k l
      rw [←Ruler.add]
      exact h _ (by omega)
  rintro ⟨v,h⟩ k l
  exact (carry x i k (n:=0) (fun z a b => h z a (by omega))).1.trans v

def hold (q : Panel) (j : Nat) := (q.distance (j+2)-1)/2

def test (q : Panel) (j k : Nat) (x : Row) :=
  q.after x (2^j*(3+8*k))

variable (q : Panel) (j k : Nat)

theorem empty_at : q.touch (test q j k (q.deck j [])) (j+2) := by
  rw [test,Queue.Panel.deck,q.clock,Queue.vacant,Nat.add_comm,←Nat.mul_succ,
    show (3+8*k).succ=4*(2*k+1) by omega,←Nat.mul_assoc,
    show 2^j*4=2^(j+2) by rw [Nat.pow_add]]
  exact q.tagged ..

theorem high_at (v : Word) : q.touch (test q j k (q.deck j (true::v))) (j+1) := by
  rw [test,Queue.Panel.deck,q.clock,Queue.formula,Queue.body,←Nat.mul_add,
    show 4+2*true.toNat+8*Queue.body v+1+(3+8*k)=2*(2*(2*(Queue.body v+k)+2)+1) by
      simp;omega,←Nat.mul_assoc,←Nat.pow_succ]
  exact q.tagged ..

theorem low_at (v : Word) :
    test q j k (q.deck j (false::v)) (q.tap (j+2))=false := by
  have h := congrFun (delayed q j (false::v) (fun _ => k)) .late
  rw [readAt,date,due,show index j .late=j+2 from rfl,
    show 2^j*3+2^(j+2)*(2*k)=2^j*(3+8*k) by
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_assoc,←Nat.mul_add]
      congr 2;omega] at h
  exact h

theorem diagonal (w : Word) :
    Holds (test q j k (q.deck j w)) (q.tap (j+2)) (hold q j) ↔ w=[] := by
  rw [holds_iff]
  have a := (q.geometry (j+2)).2.1
  cases w with
  | nil =>
    have g := empty_at q j k
    refine iff_of_true ⟨g.2,fun z l r => ?_⟩ rfl
    exact ((q.blank ..).mp g.1).2 z l (by unfold hold at r;omega)
  | cons b v =>
    apply iff_of_false _ (by simp)
    intro h
    cases b
    · exact Bool.false_ne_true ((low_at q j k v).symm.trans h.1)
    have g := high_at q j k v
    have y := (q.geometry (j+1)).2.1
    have m := distance q (j+1)
    exact Bool.false_ne_true ((h.2 _ (q.decreasing (show j+1<j+2 by omega))
      (by unfold hold;omega)).symm.trans g.2)

theorem sharp : ¬Holds (test q j k (q.deck j [])) (q.tap (j+2)) (hold q j+1) := by
  intro h
  have a := (q.geometry (j+2)).2.1
  have l := (q.geometry (j+2)).1
  have p := ((q.blank ..).mp (empty_at q j k).1).1
  exact Bool.false_ne_true ((((holds_iff ..).mp h).2 q.source (by omega)
    (by unfold hold;omega)).symm.trans p)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
