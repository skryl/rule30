import Rule30.DoubleRelayBypassRead

/-!
Reverse just the literal selector four ticks after the first division
launch. The current branch and amounts stay intact. Every later launch
uses the same automatic word, with the physical packet selecting its
arithmetic mode and both counter amounts.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (Stage up gap slots span parity result change Prefix)
open RelayRuler (Ready Stream mask bias extent padding rowAt fork)
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (Valid readJob)
open RelayTrack (Matches)
open Feedback.Wall

variable {x y b n w t : Nat} {g e : Bool}

def switched (x y : Nat) (g e : Bool) := fork x y (gap x y) g e
def wait (d n : Nat) := 1040*(2*d-n)-4

theorem size (x y : Nat) : 2*gap x y≤slots x y := by rw [RelayBits.upper,span];omega

theorem credit (p : 0<gap x y) (l : n≤2*gap x y) :
    Valid (up x y+up y x) (slots x y-n) (.send n (span (gap x y)-n)) := by
  rw [Valid,RelayBits.upper]
  unfold up gap span at *
  omega

theorem matched (x y : Nat) (g e : Bool) :
    Matches mask (up x y) (up y x) g (1040*(slots x y-2*gap x y)+4) (switched x y g e) := by
  let n := 2*gap x y
  have z : Matches mask (up x y) (up y x) g (1040*(slots x y-n)) (rowAt x y g n) :=
    fun _ _ => rfl
  have r := z.advance 4
  cases e
  · exact r
  apply r.changed
  change center n (padding x y)+72<6*↑(distance (slots x y) (padding x y))+99+
    ↑(1040*(slots x y-n)+4:Nat)
  have := size x y
  unfold center distance n;omega

theorem entry_test (d w : Nat) (h : 0<w) (g : Bool) :
    checkpoint d (Stage.entry w) g 4=
      if mode d w && g then none else some (branch w g) := by
  rw [checkpoint,Stage.entry_group _ h,if_neg (show (4:Nat)≠0 by decide)]
  generalize mode d w=m
  unfold Stage.entry
  split
  · rw [show branch w g=branch (2*(w/2)+1) g by rw [show 2*(w/2)+1=w by omega]]
    cases m <;> cases g <;> rfl
  rw [show branch w g=branch (2*(w/2-1+1)) g by rw [show 2*(w/2-1+1)=w by omega]]
  cases m <;> cases g <;> rfl

theorem comparison (x y : Nat) (g e : Bool) (p : 0<gap x y)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let d := gap x y
    let c := center (2*d) (padding x y)
    let a := switched x y g e
    let f := result x y g ^^ parity d
    current a b=some (branch d f) ∧ a (c+72)=(f ^^ e) ∧ a (c+74)=f ∧
    (∀ t, detector.fires (run a t) ↔ 4+t=Choice.time (2*d) (padding x y) ∧
      (result x y g ^^ e)=false) := by
  have s := RelayRuler.start x y g p
  have a := (s.check p e).2
  have l := size x y
  have h (i : Bool) : Ferry.level (run (switched x y g e) 1)
      (center (2*gap x y) (padding x y)) 5 i=2*gap x y := by
    unfold switched fork
    generalize q : 2*gap x y=k at s ⊢
    cases k
    · omega
    exact s.level _ _
  have q : readJob (run (switched x y g e) 1) (center (2*gap x y) (padding x y)) 5
      (up x y+up y x) (slots x y-2*gap x y)=(Stage.entry (gap x y)).raw (gap x y) := by
    have v := credit p (n:=2*gap x y) (by omega)
    rw [Valid] at v
    rw [readJob,h,h,(Stage.entry_later _).raw,Stage.entry_size _ p,Ferry.identify,
      show max (2*gap x y) (2*gap x y)=2*gap x y by omega,if_neg (by omega)]
    congr 1;omega
  refine ⟨?_,a.1,a.2,(s.after p e).2⟩
  dsimp only
  rw [observed (matched x y g e) (by decide) (by omega) (by omega),
    show slots x y-(slots x y-2*gap x y)=2*gap x y by omega,inspect,if_neg (by decide),if_pos rfl,q]
  have r := Stage.entry_valid (RelayBits.Prefix.first p)
  rw [launchPC,Stage.recover r,original r,RelayRuler.entry _ p,Bool.xor_false]
  rw [show switched x y g e (center (2*gap x y) (padding x y)+74)=(result x y g ^^ parity (gap x y)) from a.2,entry_test _ _ p,initial];rfl

theorem live (x y : Nat) (g e : Bool) (l : n<2*gap x y) :
    Stream n (padding x y) (result x y g ^^ e)
      (run (switched x y g e) (wait (gap x y) n)) := by
  have s := RelayRuler.start x y g (by omega)
  unfold switched fork wait
  generalize q : 2*gap x y=k at s ⊢
  cases k with
  | zero => omega
  | succ k =>
    have a := (s.respond e).later n (by omega)
    rw [← run_add,show 1036+1040*(k-n)=1040*(k+1-n)-4 by omega] at a
    exact a

theorem read (x y : Nat) (g e : Bool) (l : n<2*gap x y)
    (u : t<1040) (m : t≤1040*n+8) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let d := gap x y
    let a := Stage.locate d n
    current (run (switched x y g e) (wait d n+t)) b=
      checkpoint d a (result x y g ^^ e ^^ parity a.magnitude) t := by
  have k := size x y
  have p : 0<gap x y := by omega
  obtain ⟨r,v,_,q⟩ := (live x y g e l).align p (by omega)
  have a := (matched x y g e).advance (wait (gap x y) n+t)
  rw [show 1040*(slots x y-2*gap x y)+4+(wait (gap x y) n+t)=
      1040*(slots x y-n)+t by unfold wait;omega] at a
  dsimp only
  rw [observed a u (by omega) (by omega),show slots x y-(slots x y-n)=n by omega,run_add,q]
  apply located v _ _ m u
  rw [(RelayRuler.identify _ _ p (by omega)).2.1];exact credit p (by omega)

end Rule30.Two.RelayBypass
