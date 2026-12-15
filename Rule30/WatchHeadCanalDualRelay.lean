import Rule30.WatchHeadCanalDualCorrection

/-! One receiving plate handles both contacts. The upper tail
is free after the later contact. Every bit below the exposed
site agrees across the two branches at this instant. -/
namespace Rule30.Cable.Dual.Guard
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Cable.Oscillator (count pin)
open Center.Reverse (word)
open Carrier (ray)
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
set_option maxRecDepth 4500

def post (T : Nat) := Oscillator.pin T+16
def medium (T : Nat) (b : Bool) := translate (Carrier.ray cold (phase b)) (post T-1)
def pad (T : Nat) (b : Bool) := Key.load (medium T b) 16 (Oscillator.count T) true
def Meets (x y : Row) (m : Int) (v : Bool) :=
  (∀i<m,x i=y i) ∧ x m=(y m ^^ v)
def Pass (T : Nat) (x : Row) (d : Nat) (v : Bool) :=
  Key.Open (run x d) (Oscillator.count T) true ∧ run x d (Oscillator.pin T)=v

variable {T : Nat} {b v : Bool} {x y : Row} {m : Int}

theorem previousBit (T : Nat) (b : Bool) (t : Nat) (l : t<16) :
    run (pad T b) t (post T-↑t-1)=false := by
  rw [pad,Key.saved _ _ _ _ _ _ (by change Oscillator.pin T-↑(16:Nat)+↑t≤_;unfold post;omega),
    medium,translated,show post T-↑t-1-(post T-1)=0-↑t by omega]
  exact (congrArg (fun z : Row => z 0) (Carrier.add cold (phase b) t)).symm.trans (zero _)

theorem low (T : Nat) (b : Bool) (i : Int) (l : post T-28≤i) : pad T b i=medium T b i :=
  Key.saved (medium T b) 16 (Oscillator.count T) true 0 i (by
    change Oscillator.pin T-↑(16:Nat)+↑(0:Nat)≤i
    unfold post at l;omega)

theorem high (T : Nat) (b : Bool) : pad T b (post T)=true := by
  rw [low _ _ _ (by omega),medium,translate,show post T-(post T-1)=1 by omega]
  cases b <;> decide +kernel

theorem highLast (T : Nat) (b : Bool) : run (pad T b) 16 (Oscillator.pin T)=true := by
  rw [pad,Key.saved _ _ _ _ _ _ (by change Oscillator.pin T-↑(16:Nat)+↑(16:Nat)≤_;omega),
    medium,translated,show Oscillator.pin T-(post T-1)=1-↑(16:Nat) by unfold post;omega]
  change Carrier.ray (Carrier.ray cold (phase b)) 16 1=true
  rw [←Carrier.add,Nat.add_comm,Carrier.add,normal (by decide : 4∣16)]
  cases b <;> decide +kernel

theorem shape (T : Nat) (b : Bool) : word (pad T b) (post T-28) 29=plate b := by
  rw [same (y:=medium T b) (fun i l _ => low T b i l)]
  have c : word (medium T b) (post T-28) 29=word (Carrier.ray cold (phase b)) (-27) 29 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases l : j<29
    · rw [Center.word_bit _ _ l,Center.word_bit _ _ l,medium,translate]
      congr 1;omega
    have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) z),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) z)]
  rw [c]
  cases b <;> decide +kernel

theorem Meets.advance (h : Meets x y m v) (a : y (m-1)=false) :
    Meets (step x) (step y) (m-1) v := by
  constructor
  · intro i l
    rw [step,step,h.1 _ (by omega),h.1 _ (by omega),h.1 _ (by omega)]
  rw [step,step,h.1 _ (by omega),h.1 _ (by omega),Int.sub_add_cancel,h.2,a]
  simp [localRule,Bool.xor_assoc]

theorem finish {k d : Nat} (l : k+d=16)
    (h : Meets x (run (pad T b) k) (post T-↑k) v) :
    Pass T x d (!v) := by
  induction d generalizing x k with
  | zero =>
    rw [show k=16 by omega,show post T-↑(16:Nat)=Oscillator.pin T by unfold post;omega] at h
    refine ⟨Key.preserved (Key.opens (medium T b) 16 (Oscillator.count T) true) h.1,?_⟩
    rw [run,h.2,highLast,Bool.true_xor]
  | succ d ih =>
    have g := h.advance (previousBit T b k (by omega))
    rw [show post T-↑k-1=post T-↑(k+1:Nat) by omega] at g
    have r := ih (k:=k+1) (x:=step x) (by omega) g
    unfold Pass at *
    rw [show d+1=1+d by omega,run_add]
    exact r

theorem released (h : ∀i<post T,x i=pad T b i) :
    Pass T x 16 (x (post T)) := by
  have q : Meets x (run (pad T b) 0) (post T-↑(0:Nat)) (!x (post T)) := by
    rw [run,Int.natCast_zero,Int.sub_zero]
    exact ⟨h,by rw [high,Bool.true_xor,Bool.not_not]⟩
  simpa only [Bool.not_not] using finish (d:=16) rfl q

theorem early (a : Int) (e : a+4=post T)
    (c : x a=true) (h : ∀i<post T,run x 4 i=pad T b i)
    (k : run x 4 (post T)=true) (s : select (word x a 9)=b) :
    Pass T (flipCell x a) 20 false := by
  have r : ∀i<post T+1,run x 4 i=pad T b i := by
    intro i l
    by_cases p : i=post T
    · rw [p,k,high]
    exact h i (by omega)
  have w : word (run x 4) (a-24) 29=plate b := by
    rw [show a-24=post T-28 by omega,same (y:=pad T b) (fun _ _ l => r _ (by omega)),shape]
  have f (i : Int) (g : i≤post T-10) : run x 14 i=run (pad T b) 10 i := by
    rw [show 14=4+10 from rfl,run_add]
    exact (Sluice.ordinary _ (post T+1) 10).west (x:=pad T b) r 10 (by decide) i (by omega)
  obtain ⟨lo,hi⟩ := veto c (by rw [e,k]) w s
  rw [show a-6=post T-↑(10:Nat) by omega] at lo hi
  have q : Meets (run (flipCell x a) 14) (run (pad T b) 10) (post T-↑(10:Nat)) true :=
    ⟨fun i g => (lo i g).trans (f i (by omega)),by rw [hi,f _ (by omega),Bool.xor_true]⟩
  unfold Pass
  rw [show 20=14+6 by decide,run_add]
  exact finish (d:=6) rfl q

end Rule30.Cable.Dual.Guard
