import Rule30.TwoFeedbackBranchInput

/-!
One comparison experiment can contain any number of single-site
interventions. All sites and times are determined by the command
lengths and the requested forces. No simulated label, register or
source outcome is supplied to the Rule 30 evolution.
-/
namespace Rule30.Two.Feedback.Control.Branch
open Wall (detector)
open Recurrent (frame toggle)

abbrev Script := Nat → Option Bool

def skip (e : Script) : Script := fun n => e (n+1)
def idle : Script := fun _ => none

def wait : Option Bool → Nat
  | none => 0
  | some b => tick b

def center (n d : Nat) : Int := 6*↑(42*n+d)

def press (u : Row) (c : Int) : Option Bool → Row
  | none => u
  | some b => toggle (run u (tick b)) (c+site b)

def recode (l : Level) : Option Bool → Level
  | none => l
  | some b => set l b

def play (d : Nat) : List Nat → Script → Row → Nat → Row
  | [],_,u,t => run u t
  | k::ks,e,u,t =>
    let r := press u (center (k+ks.sum) d) (e 0)
    let m := wait (e 0)
    if t<m then run u t else if t<546*k then run r (t-m)
    else play d ks (skip e) (run r (546*k-m)) (t-546*k)

theorem ordinary_play (d : Nat) (ks : List Nat) (u : Row) (t : Nat) :
    play d ks idle u t=run u t := by
  induction ks generalizing u t with
  | nil => rfl
  | cons k ks ih =>
    rw [play]
    change (if t<0 then _ else if t<546*k then run u (t-0)
      else play d ks idle (run u (546*k-0)) (t-546*k))=_
    rw [if_neg (by omega)]
    split
    · rfl
    rw [ih,← run_add,show 546*k-0+(t-546*k)=t by omega]

def lengths (ws : List Word) := ws.map List.length

theorem sum_lengths (ws : List Word) : (lengths ws).sum=ws.flatten.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change w.length+(lengths ws).sum=(w++ws.flatten).length
    rw [ih,List.length_append]

def score : List Word → Script → Level → Level
  | [],_,l => l
  | w::ws,e,l => score ws (skip e) (eval w (recode l (e 0)))

theorem idle_score (ws : List Word) (l : Level) : score ws idle l=eval ws.flatten l := by
  induction ws generalizing l with
  | nil => rfl
  | cons w ws ih =>
    change score ws idle (eval w l)=eval (w++ws.flatten) l
    rw [ih,compose]

variable {r : Row} {u v w : Word} {l : Level} {d : Nat}

theorem remote (r : Row) (w : Word) (d : Nat) (b : Bool) :
    press (board r w d) (center w.length d) (some b)=board (edit r b) w d := by
  funext i
  unfold board Wall.place edit
  rw [press,toggle,toggle,Recurrent.translate]
  unfold center distance
  split <;> split <;> first | rfl | omega

private theorem brief (o : Option Bool) : wait o≤2 := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

theorem resume_block (a : Live r (u++v) l d) (h : 0<u.length) (o : Option Bool) :
    ∃ s, Live s v (eval u (recode l o)) d ∧
      run (press (board r (u++v) d) (center (u++v).length d) o) (546*u.length-wait o)=
        board s v d := by
  cases o with
  | none => exact ⟨_,a.visit⟩
  | some b =>
    refine ⟨after r b u.length,⟨execute a.ready h b,a.space.suffix⟩,?_⟩
    rw [remote,wait]
    funext i
    unfold board Wall.place distance
    rw [Recurrent.translate,physical _ _ h,List.length_append]
    congr 1
    omega

private theorem quiet_press (a : Live r w l d) (h : 0<w.length) (o : Option Bool) {t : Nat}
    (e : wait o+t≤546*w.length) :
    ¬detector.fires (run (press (board r w d) (center w.length d) o) t) := by
  cases o with
  | none => exact (a.space.guarded h).silent a.ready.base (by omega)
  | some b =>
    rw [remote]
    rw [wait] at e
    apply (a.space.guarded h).edited a.ready.base (m:=tick b) (by omega)
    intro i hi
    exact if_neg (by unfold site;split <;> omega : i≠site b)

/-- Every edited run has an exact terminal alarm theorem, including
silence during all early and edited slices. -/
theorem full {ws : List Word} (a : Live r ws.flatten l d)
    (h : ∀ w ∈ ws, 0<w.length) (e : Script) (f : low (score ws e l)=false) (t : Nat) :
    detector.fires (play d (lengths ws) e (board r ws.flatten d) t) ↔
      t=13*distance ws.flatten d+4 ∧ score ws e l=0 := by
  induction ws generalizing r l e t with
  | nil => exact a.alarm f t
  | cons w ws ih =>
    have p : 0<w.length := h w (by simp)
    have u : 0<(w++ws.flatten).length := by rw [List.length_append];omega
    have b := brief (e 0)
    change Live r (w++ws.flatten) l d at a
    change detector.fires (play d (w.length::lengths ws) e (board r (w++ws.flatten) d) t) ↔
      t=13*distance (w++ws.flatten) d+4 ∧ score ws (skip e) (eval w (recode l (e 0)))=0
    rw [play,sum_lengths,← List.length_append]
    split
    · exact iff_of_false ((a.space.guarded u).silent a.ready.base (by omega)) (by unfold distance;omega)
    split
    · exact iff_of_false (quiet_press a u (e 0) (by rw [List.length_append];omega))
        (by unfold distance;rw [List.length_append];omega)
    obtain ⟨s,g,k⟩ := resume_block a p (e 0)
    rw [k,ih g (fun i v => h i (List.mem_cons_of_mem _ v)) _ f]
    exact and_congr (by unfold distance;rw [List.length_append];omega) Iff.rfl

end Rule30.Two.Feedback.Control.Branch
