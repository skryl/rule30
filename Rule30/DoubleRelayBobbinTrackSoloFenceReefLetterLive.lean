import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterWire

/-! Two simultaneous stationary readings. The first sees the sending letter and the second sees its freshly generated copy at the true queue address. Every intervening head is on one of the same two readers. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter
open Door
open HiddenTile.Ivy.Fifo (Word)
variable {x : Row} {q : Bool} {n i j k : Nat}

abbrev SetUp (x : Row) (n i : Nat) (b : Bool) := At x (site n i) b

theorem transfer (h : SetUp x n i q) :
    At (run x (atTurn i)) (15*↑n) q := by
  rw [show atTurn i=6*(5*(i+1)) by unfold atTurn;omega]
  exact h.endPoint (by unfold site;omega)

theorem senderRead (h : SetUp x n i q) (l : i<n) (u : j≤i) :
    sender x (15*↑n) (atTurn j)=partAt (input n i q) j := by
  rcases Nat.eq_or_lt_of_le u with rfl|e
  · rw [partRead (a:=!q) (b:=false) (c:=q) (current l q),
        show atTurn j=6*(5*(j+1)) by unfold atTurn;omega]
    exact (signal h (by unfold site;omega) (by omega)).1
  rw [before e]
  exact (earlier h (n:=i+1) (j:=j+1) (y:=15*↑n) (by unfold site;omega)
    (by omega) (by omega)).1

/-- The second station reads the tail of the initial word and all
appended letters through the one whose middle high changes the phase. -/
theorem receiverRead (h : SetUp x n i q) (l : i<n) (u : i<j) (v : j≤n+i) :
    receive x 0 (atTurn j)=partAt (input n i q) j := by
  rcases Nat.eq_or_lt_of_le v with rfl|e
  · rw [partRead (a:=true) (b:=q) (c:=false) (receipt l q),
        show atTurn (n+i)=6*(5*(n+i+1)) by unfold atTurn;omega]
    exact (signal h (by unfold site;omega) (by omega)).2
  rw [between l u e]
  exact (earlier h (n:=n+i+1) (j:=j+1) (y:=0) (by unfold site;omega)
    (by omega) (by omega)).2

def distance (n k : Nat) : Int := 15*↑n-3*↑k
def pass (i k : Nat) := atTurn i+6*k

theorem hand (h : SetUp x n i q) (k : Nat) :
    At (run x (pass i k)) (distance n k) q := by
  rw [pass,run_add]
  exact (transfer h).relay k

/-- Whole 100 or 110 words written by every relay, on the same
unedited row. The middle sample is the next relay's sole input. -/
theorem generated (h : SetUp x n i q) (k : Nat) :
    receive x (distance n k) (pass i k)=reply q := by
  rw [show pass i k=6*(5*(i+1)+k) by unfold pass atTurn;omega]
  exact (signal h (by unfold site distance;omega) (by omega)).2

theorem written (h : SetUp x n i true) (l : i<n) :
    let w := input n i true
    (tape w (3*i+2)).head?=some (run x (atTurn i) (15*↑n+2)) ∧
    post (3*i+2) true=receive x (distance n 1) (pass i 1) ∧
    3*i+2+(tape w (3*i+2)).length+1=3*(n+i)+1 ∧
    receive x (distance n 1) (pass i 1)=receive x 0 (atTurn (n+i)) ∧
    (tape w (3*(n+i)+1)).head?=some (run x (atTurn (n+i)) 2) := by
  have e := hand h (5*n)
  have g := generated h (5*n)
  rw [show pass i (5*n)=atTurn (n+i) by unfold pass atTurn;omega,
      show distance n (5*n)=0 by unfold distance;omega] at e g
  have v := e.live
  rw [Int.zero_add] at v
  dsimp only
  rw [(transfer h).live,generated h,g,v]
  obtain ⟨a,b,c,d⟩ := address l
  exact ⟨a,b,c,rfl,d⟩

theorem selected (h : SetUp x n i true) :
    heard x (15*↑n) (atTurn i) ∧ heard x 0 (atTurn (n+i)) ∧
    First x (atTurn (n+i)+1) := by
  have a : heard x (15*↑n) (atTurn i) := by
    rw [show atTurn i=6*(5*(i+1)) by unfold atTurn;omega]
    exact h.hear (by unfold site;omega)
  have b : heard x 0 (atTurn (n+i)) := by
    rw [show atTurn (n+i)=6*(5*(n+i+1)) by unfold atTurn;omega]
    exact h.hear (by unfold site;omega)
  have m := h.station (n:=n+i+1) rfl
  exact ⟨a,b,(m.2.mpr rfl),m.1⟩

theorem alarm (l : i<n) (b : Bool) :
    (∃t,bell (field n i b) t) ↔ halts (input n i b) := by
  rw [Letter.exact l]
  cases b
  · rw [blank]
    exact iff_of_false (fun ⟨t,e⟩ => silent t e) (by decide)
  exact iff_of_true ⟨_,(selected (ready n i true)).2.2.1⟩ rfl

end Letter

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
