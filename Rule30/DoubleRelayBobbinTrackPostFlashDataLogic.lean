import Rule30.DoubleRelayBobbinTrackPostFlashDataRun

/-! A third observation on the same stationary column computes NOR of
the two generated letters. Every diagnostic case uses the same date.
No extra input cell is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

namespace View

def response (a b e f : Bool) :=
  (Ray.walk (lastFrame a b e f 6) (4679-tickB a b)).testBit (width 6-4679-7)

private theorem gate : ∀a b e f : Bool,
    response a b e f=(!(xor a e || xor b f)) := by
  decide +kernel

theorem nor (a b e f : Bool) :
    column a b e f 4679=(!(xor a e || xor b f)) := by
  have g := geometry a b
  have w : 4679+7≤width 6 := by decide
  rw [column,trial,if_neg (by omega),if_neg (by omega)]
  have q := forward (lastTop a b e f 6) (4679-tickB a b) (width 6-4679-7)
  rw [show (9:Int)-↑(width 6)+↑(tickB a b)+↑(4679-tickB a b:Nat)+↑(width 6-4679-7:Nat)=2
    by omega] at q
  exact q.trans (gate a b e f)

end View

def logic (c : Nat → Bool) (t : Nat) := c (t+1+4651)

theorem combined (a b e f : Bool) {t : Nat} (h : sync (column a b e f) t) :
    let c := column a b e f
    logic c t=(!((sample c t).1 || (sample c t).2)) ∧
    logic c t=(!(trial a b e f (tickA a b) (siteA a b) ||
      !trial a b e f (tickB a b) (siteB a b))) := by
  have g := anchor a b e f
  have q : t=27 := by
    rcases Nat.lt_trichotomy t 27 with l|l|l
    · exact False.elim (g.2 t l h.1)
    · exact l
    exact False.elim (h.2 _ l g.1)
  subst t
  dsimp only
  rw [←show (sample (column a b e f) 27).1=trial a b e f (tickA a b) (siteA a b)
        from congrArg Prod.fst (physical a b e f h),
      ←show (sample (column a b e f) 27).2=(!trial a b e f (tickB a b) (siteB a b))
        from congrArg Prod.snd (physical a b e f h),
      recovery _ _ _ _ h]
  exact ⟨View.nor ..,View.nor ..⟩

theorem unedited (a b : Bool) :
    run (board a b) 4679 2=(!(a || b)) := by
  rw [←ordinary]
  exact (View.nor a b false false).trans (by simp)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data

namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
set_option Elab.async false

theorem six (a b : Bool) : run (board a b) 4679 2=true ↔ tape a b 6=[] := by
  rw [unedited]
  cases a <;> cases b <;> decide +kernel

/-- Even a fixed parity of arbitrarily many initial cells, in either
polarity, cannot already contain the answer as a raw bit. -/
def parity : List Int → Row → Bool
  | [],_ => false
  | j::js,x => xor (x j) (parity js x)

private theorem affine (j : Int) :
    xor (board false false j) (board false true j)=
      xor (board true false j) (board true true j) := by
  simp only [board,Flare.Rounds.install]
  split
  · rfl
  rw [←Nat.testBit_xor,←Nat.testBit_xor,
    show (fuel false false ^^^ fuel false true)=(fuel true false ^^^ fuel true true) by decide]

theorem independent (js : List Int) (p : Bool) :
    ¬∀a b, xor p (parity js (board a b))=run (board a b) 4679 2 := by
  have h : xor (parity js (board false false)) (parity js (board false true))=
      xor (parity js (board true false)) (parity js (board true true)) := by
    have g : ∀a b c d : Bool,xor (xor a b) (xor c d)=xor (xor a c) (xor b d) := by decide
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [parity]
      rw [g,g (board true false j) _ (board true true j),affine,ih]
  intro r
  have u (a b : Bool) : parity js (board a b)=xor p (!(a || b)) := by
    rw [←unedited,←r a b]
    cases p <;> simp
  rw [u,u,u,u] at h
  cases p <;> contradiction

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
