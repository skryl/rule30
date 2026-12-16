import Rule30.CollisionCutoffFeed

/-! Spacetime bounds for a sequence of single-site interventions.
The western timing region cannot enter the computation before
the cutoff. The interventions cannot affect the detector while
the comparison packets are still being consumed. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Ruler Weighted
set_option maxRecDepth 5000

variable {x y : Row} {j i a : Int}

theorem light (h : ∀u : Int,a≤u → x u=y u) (t : Nat) (l : a+↑t≤i) :
    run x t i=run y t i := by
  apply light_cone
  intro k r _
  exact h k (by omega)

theorem insertLight (j : Int) (h : ∀u : Int,a≤u → x u=y u) (c : Token)
    (l : a+432≤i) : insert j x c i=insert j y c i := by
  unfold insert set
  split
  · rfl
  exact light h _ l

theorem shared (w : Feed) (t : Nat) (h : ∀u : Int,a≤u → x u=y u)
    (l : a+↑t≤i) : trace j x w t i=trace j y w t i := by
  induction w generalizing j x y t a with
  | nil => exact light h _ l
  | cons c w ih =>
    rw [trace,trace]
    split
    · exact light h _ l
    split
    · exact light (a:=a+432) (fun _ v => insertLight _ h _ v) _ (by omega)
    apply ih (a:=a+↑(cost c)) _ _ (by omega)
    intro k r
    unfold depart
    have z := costBound c
    exact light (a:=a+432) (fun _ v => insertLight _ h _ v) _ (by omega)

theorem untouched (x : Row) (j : Int) (c : Token) (s : Nat) (i : Int)
    (l : i+↑s<j-212) :
    run (insert j x c) s i=run x (432+s) i := by
  rw [run_add]
  apply light_cone
  intro k _ r
  exact if_neg (by omega)

theorem far (x : Row) (w : Feed) (t : Nat) (l : i+↑t≤j-3586*↑w.length) :
    trace j x w t i=run x t i := by
  induction w generalizing j x t with
  | nil => rfl
  | cons c w ih =>
    rw [List.length_cons] at l
    rw [trace]
    split
    · rfl
    split
    · rw [untouched _ _ _ _ _ (by omega),show 432+(t-432)=t by omega]
    have z := costBound c
    rw [ih _ _ (by unfold shift;omega),depart,←run_add,
      untouched _ _ _ _ _ (by omega),show 432+(cost c-432+(t-cost c))=t by omega]

def startAt (w : Feed) := originAt w.length 0
def total (w : Feed) := base (initial w)
def live (w : Feed) := trace (startAt w) (input (initial w)) w
def shadow (w : Feed) := trace (startAt w) (raw (total w) (program (initial w))) w
def exitAt (w : Feed) := startAt w+↑(delay w)-3586*↑w.length

theorem lengths (w : Feed) :
    (initial w).length=w.length ∧ (fed w).length=w.length := by simp [initial,fed]

theorem dt (w : Feed) :
    delay w=total w+60*count (fed w) ∧ delay w≤2*total w ∧ delay w%12=0 := by
  have h := (timed (fed w)).2.1
  have b := bound (fed w)
  rw [show base (fed w)=total w by simp [base,total,initial,fed]] at h b
  exact ⟨h,by unfold delay;omega,multiple _ _⟩

theorem space (w : Feed) :
    startAt w-3586*↑w.length=port (total w)+156*↑(Index.guards (total w)) := by
  unfold startAt originAt port due Index.guards total base
  rw [(lengths w).1]
  omega

theorem unchanged (w : Feed) (t : Nat) (i : Int) (l : t≤delay w)
    (r : i≤27) : live w t i=run (input (initial w)) t i := by
  apply far
  rw [space]
  have h := (dt w).2.1
  unfold port due Index.guards
  omega

theorem upper (w : Feed) (t : Nat) (i : Int) (l : port (total w)+↑t≤i) :
    live w t i=shadow w t i := by
  apply shared _ _ _ l
  intro k a
  exact if_neg (by unfold total at a;omega)

theorem arrives (w : Feed) :
    Chain.Tape (shadow w (delay w)) (exitAt w) (guards (Index.guards (total w))) ∧
    alarm (shadow w (delay w)) (exitAt w) := by
  obtain ⟨h,z⟩ := loaded (total w) (program (initial w))
  have e : Index.origin (total w) (program (initial w))=startAt w := by
    rw [total,address,(lengths w).1];rfl
  rw [e] at h z
  exact sendAll w h (quiet _) z

end Rule30.Collision.Cutoff.Lace
