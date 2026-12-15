import Rule30.DoubleRelayBypassSeed

/-!
A finite encoder for the immediately active test. Its left exterior
alternates, its right exterior is blank and its two choices for a
fixed magnitude differ at one physical input site.
-/
namespace Rule30.Two.RelayBypass.Seed
open RelayBits (up gap slots span)
open RelayRuler (extent padding install mask)
open Feedback.Wall
open Choice (center)
open Choice.Index (tag)

def age (w : Nat) := 1040*w+4
def offset (w : Nat) : Int := -66*↑(extent 0 w)-↑(age w)
def width (w : Nat) := 84*extent 0 w+139+2*age w
def site (w : Nat) := center (2*w) (padding 0 w)+72

theorem indexed (w : Nat) : gap 0 w=w ∧ slots 0 w=3*w := by
  simp [gap,RelayBits.upper,span]

theorem common (w : Nat) : row w false=run (install 0 w false) (age w) := by
  rw [row,switched,RelayRuler.fork,RelayBits.change,if_neg (by decide),RelayRuler.rowAt,
    (indexed w).1,(indexed w).2,show 3*w-2*w=w by omega,← run_add]
  rfl

theorem off (w : Nat) (e : Bool) (i : Int) (l : i≠site w) :
    row w e i=run (install 0 w false) (age w) i := by
  rw [← common]
  cases e
  · rfl
  exact Decidable.byContradiction (fun k => l ((isolated w false i).mp k))

private theorem left (w : Nat) (i : Int) (l : i< -66*↑(extent 0 w)) :
    install 0 w false i=stripe i := by
  let x := up 0 w
  let y := up w 0
  let m := extent 0 w
  have p : Feedback.Pad.Fixed (RelayTrack.line mask (max x y) (.pair x y) (padding 0 w)) m := by
    have f := Feedback.Pad.finite (RelayTrack.words mask (max x y) (.pair x y)) (padding 0 w)
    rw [RelayTrack.size,show Feedback.Pad.width (2*max x y) (padding 0 w)=m by
      change Feedback.Pad.width (2*max x y) (padding 0 w)=Choice.distance (max x y) (padding 0 w)
      unfold Feedback.Pad.width Choice.distance;omega] at f
    exact f
  change Choice.Index.put (RelayTrack.raw mask x y false) m (i-6*m)=_
  change i< -66*↑m at l
  rw [Choice.Index.put,if_neg (by omega),RelayTrack.raw,Feedback.seed,if_pos (by omega)]
  change RelayTrack.line mask (max x y) (.pair x y) (padding 0 w) (i-6*m)=_
  rw [p _ (by omega),stripe,stripe]
  apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

private theorem stationary (t : Nat) : run stripe t=stripe := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    funext i
    have a := adjacent (i-1)
    have b := adjacent i
    rw [Int.sub_add_cancel] at a
    rw [Rule30.step]
    cases p : stripe (i-1) <;> cases q : stripe i <;> cases r : stripe (i+1) <;>
      simp [p,q,r,localRule] at a b ⊢

theorem west (w : Nat) (e : Bool) (i : Int) (l : i<offset w) : row w e i=stripe i := by
  unfold offset at l
  rw [off _ _ _ (by unfold site center Choice.distance;omega)]
  refine Eq.trans ?_ (congrFun (stationary (age w)) i)
  apply light_cone
  intro j _ h;exact left _ _ (by omega)

theorem east (w : Nat) (e : Bool) (i : Int) (l : offset w+width w≤i) : row w e i=false := by
  unfold offset width at l
  have q : extent 0 w=Choice.distance (slots 0 w) (padding 0 w) := rfl
  have u := (indexed w).2
  rw [off _ _ _ (by unfold site center;unfold Choice.distance at *;omega)]
  have h := RelayTrack.edge mask (up 0 w) (up w 0) false (age w)
  apply h.2
  change tag (extent 0 w)+↑(age w)<i
  unfold tag;omega

def encoding := Feedback.patch Feedback.Parity.period
  (fun v => offset (v.tail.length+1)) (fun v => width (v.tail.length+1))
  (fun v => row (v.tail.length+1) (v.headD false))

def input (w : Nat) (e : Bool) := e::List.replicate (w-1) true

theorem launch (w : Nat) (e : Bool) (p : 0<w) :
    encoding.row (input w e)=row w e := by
  rw [encoding,Feedback.patched]
  · simp [input,List.headD,show w-1+1=w by omega]
  · intro i l
    rw [west _ _ _ l]
    have k (j : Nat) : Feedback.Parity.period.read j=decide (j%2=0) := by
      have a : ∀ n : Fin Feedback.Parity.period.bits.length,
          Feedback.Parity.period.bits.get n=decide (n.val=0) := by decide
      exact a ⟨_,Nat.mod_lt j Feedback.Parity.period.positive⟩
    rw [k,stripe]
    unfold offset age at *
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega
  exact east _ _

theorem oneSite (w : Nat) (p : 0<w) (i : Int) :
    encoding.row (input w true) i≠encoding.row (input w false) i ↔ i=site w := by
  rw [launch _ _ p,launch _ _ p]
  exact isolated w false i

theorem realizes (w : Nat) (p : 0<w) (e : Bool) :
    Halts (Two.step program) (stopped program) (branch w e) ↔
      detector.eventually (encoding.row (input w e)) := by
  rw [launch _ _ p,correct _ _ p]

end Rule30.Two.RelayBypass.Seed
