import Rule30.CollisionCutoffRoute

/-! One fixed sixteen-cell pattern, tested on every tick. After
the earliest possible arrival a stationary alternating half-line
pins site twelve high forever. The inverse stripe sees the same
quiet pair on both answers and depends only on the base duration. -/
namespace Rule30.Collision.Cutoff
open Packet Ruler Weighted
open HiddenTile (Strip)
open HiddenTile.Restart (Past under realized)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def stripe : Row := fun j => decide (j%2=0)
def setup (T : Nat) := under clock 13 (due T+1) stripe
def board (T : Nat) (cs : List Op) : Row := fun i =>
  if i<port T then setup T i else raw T cs i
def west (T : Nat) : Int := 13-4*↑(due T+1:Nat)
def east (T : Nat) (cs : List Op) := Index.origin T cs+16

def detector : Detector where
  start := 12
  pattern := List.ofFn (fun i : Fin 16 => (0x8710:Nat).testBit i.val)
  nonempty := by decide

theorem fires (x : Row) : detector.fires x ↔ alarm x 12 := by
  constructor
  · intro g i h
    have a := g ⟨i,by simpa [detector]⟩
    simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using a.symm
  intro g i
  simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using (g i.val (by simpa [detector] using i.isLt)).symm

variable {T k : Nat} {cs : List Op}

theorem left (T : Nat) (cs : List Op) : Past (board T cs) (west T) := by
  have a : Past stripe 13 := fun _ _ => rfl
  have b := a.underneath (Int.le_refl _) clock (due T+1)
  intro i h
  rw [board,if_pos (by unfold west at h;unfold port;omega)]
  exact b i h

theorem right (T : Nat) (cs : List Op) (i : Int) (h : east T cs≤i) :
    board T cs i=background (i-east T cs) := by
  rw [board,if_neg (by unfold east Index.origin at h;unfold port due;omega)]
  exact (Index.tails T cs [] _).2 h

theorem intact (T : Nat) (cs : List Op) (t : Nat) (j : Int) (l : port T≤j-↑t) :
    run (board T cs) t j=run (raw T cs) t j := by
  apply light_cone
  intro i h _
  exact if_neg (by omega)

theorem sealed (finish : result 1 cs=1) (time : duration 1 cs=T+60*k)
    (enough : 60*k≤T) (u : Nat) (i : Int) (h : i≤12) :
    run (board T cs) (due T+1+u) i=decide (i%2=0) := by
  induction u generalizing i with
  | zero =>
    have a : ∀j : Int,j<(13:Int)-↑(due T+1:Nat) → run (board T cs) 0 j=setup T j := by
      intro j l
      exact if_pos (by unfold port;omega)
    have g : ∀r,r<due T+1 →
        Strip (frame (board T cs) (0+r)) (13-↑(due T+1:Nat)-↑(0:Nat)) 2 (clock r) := by
      intro r l d p
      rw [Nat.zero_add,show (13:Int)-↑(due T+1:Nat)-↑(0:Nat)=port T by unfold port;omega,
        frame,intact _ _ _ _ (by omega)]
      exact protectedPair finish time enough _ (by omega) d p
    have z := realized (j:=13) (d:=due T+1) (t:=0) (c:=clock) (y:=stripe) a g i (by omega)
    rw [Nat.zero_add] at z
    exact z
  | succ u ih =>
    rw [←Nat.add_assoc,run,Rule30.step,localRule,ih (i-1) (by omega),ih i h]
    by_cases a : i%2=0
    · rw [decide_eq_true a,decide_eq_false (show (i-1)%2≠0 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false a,decide_eq_true (show (i-1)%2=0 by omega),
      decide_eq_true (show (i+1)%2=0 by omega)]
    rfl

theorem exact (finish : result 1 cs=1) (time : duration 1 cs=T+60*k)
    (enough : 60*k≤T) (t : Nat) :
    detector.fires (run (board T cs) t) ↔ t=due T ∧ k=0 := by
  rw [fires]
  by_cases h : t≤due T
  · rw [←first finish time enough t h]
    have e (d : Nat) := intact T cs t (12+↑d) (by unfold port;omega)
    exact ⟨fun g i r => (g i r).trans (e _),fun g i r => (g i r).trans (e _).symm⟩
  refine iff_of_false ?_ (by omega)
  intro g
  have z := g 0 (by decide)
  have p := sealed finish time enough (t-(due T+1)) 12 (by decide)
  rw [show due T+1+(t-(due T+1))=t by omega] at p
  exact Bool.false_ne_true (z.trans p)

theorem eventual (finish : result 1 cs=1) (time : duration 1 cs=T+60*k)
    (enough : 60*k≤T) : detector.eventually (board T cs) ↔ k=0 := by
  simp only [Detector.eventually,exact finish time enough,exists_eq_left]

end Rule30.Collision.Cutoff
