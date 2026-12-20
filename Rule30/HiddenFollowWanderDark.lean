import Rule30.HiddenFollowPathDark
import Rule30.HiddenFollowWander

/-!
A mixed stream of reads and all four unary panels has no false
report anywhere on its resting clock. Include every possible
boundary, independent of which branch will reach it first.
-/
namespace Rule30.HiddenFollow.Phase.Wander
open HiddenTile
open Grid.Revisit.PhaseCounter.Delay.Scan (pattern Mark)
open Plan.Packed (join)
open Tally (Placed Section width)
open Unary (Op)

def joint (a b : Section) (p : Nat) :=
  join 1 a.size (a.word p) (b.word (p+(34-b.advance)))

set_option maxRecDepth 16000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem checked (a b : Section) : ∀p : Fin 34,∀d,
    Path.spots a.size (joint a b p.val) d 17=0 := by
  cases a <;> cases b
  · decide +kernel
  · rename_i o
    cases o <;> decide +kernel
  · rename_i o
    cases o <;> decide +kernel
  rename_i u v
  cases u <;> cases v <;> decide +kernel

theorem word (a : Section) {p q : Nat} (l : p%34=q%34) : a.word p=a.word q := by
  cases a <;> simp only [Section.word,body,Unary.body,l]

theorem excluded (a b : Section) (d : Bool) (p : Nat) :
    Path.spots a.size (joint a b p) d 17=0 := by
  have z := checked a b ⟨p%34,by omega⟩ d
  dsimp only [joint] at z ⊢
  rw [word a (q:=p) (by omega),word b (q:=p+(34-b.advance)) (by omega)] at z
  exact z

private theorem lo {n i x y : Nat} (l : i<n) :
    (join 1 n x y).testBit i=x.testBit i := by
  simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
    (Plan.Packed.join_left (x:=x) (y:=y) (show 0<1 by decide) l)

private theorem hi {n i x y : Nat} (l : n≤i) :
    (join 1 n x y).testBit i=y.testBit (i-n) := by
  simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
    (Plan.Packed.join_right (x:=x) (y:=y) (L:=1) (j:=0) l)

variable {x : Row} {i j : Int} {p : Nat} {u v : List Section} {b : Section} {d : Bool}

theorem quiet (h : Placed x j p v) (l : i<j) (w : j-↑(width v)≤i)
    (edge : ∀k : Nat,k<16 → j+↑k<i+17 →
      x (j+↑k)=(b.word (p+(34-b.advance))).testBit k) :
    ¬Mark x i d := by
  induction v generalizing j p b with
  | nil => rw [width] at w;omega
  | cons a v ih =>
    rw [width] at w
    rw [Placed] at h
    by_cases f : i<j-↑a.size
    · apply ih (b:=a) h.2 f (by omega)
      intro k g _
      have e : 16<a.size ∧ a.advance≤34 := by cases a <;> simp [Section.size,Section.advance]
      rw [h.1 k (by omega),word a (p:=p+a.advance+(34-a.advance)) (q:=p) (by omega)]
    intro g
    let z := (i-(j-↑a.size)).toNat
    have r : z<a.size := by unfold z;omega
    have e : ∀k,k<17 → (joint a b p).testBit (z+k)=(pattern d).testBit k := by
      intro k u
      rw [←g k u,joint]
      by_cases c : z+k<a.size
      · rw [lo c,show i+↑k=j-↑a.size+↑(z+k:Nat) by unfold z;omega,h.1 _ c]
      rw [hi (by omega),show i+↑k=j+↑(z+k-a.size:Nat) by unfold z at *;omega,
        edge _ (by omega) (by unfold z at *;omega)]
    have t := Path.track r e
    rw [excluded,Nat.zero_testBit] at t
    contradiction

theorem dark (h : Placed x j p v) (l : i+16<j) (w : j-↑(width v)≤i) (d : Bool) :
    ¬Mark x i d := quiet (b:=.sample) h (by omega) w (fun _ _ _ => by omega)

theorem take (c : Placed x j p (u++v)) : Placed x j p u := by
  induction u generalizing j p with
  | nil => trivial
  | cons a u ih =>
    rw [List.cons_append,Placed] at c
    exact ⟨c.1,ih c.2⟩

theorem skip (c : Placed x j p (u++v)) :
    Placed x (j-↑(width u)) (p+Tally.shift u) v := by
  induction u generalizing j p with
  | nil => simpa [width,Tally.shift] using c
  | cons a u ih =>
    rw [List.cons_append,Placed] at c
    rw [width,Tally.shift,show j-↑(a.size+width u)=j-↑a.size-↑(width u) by omega,
      ←Nat.add_assoc]
    exact ih c.2

theorem sizes (u : List Cmd) : width (code u)=space u ∧ Tally.shift (code u)=shift u ∧
    width (code u++[.sample])=space u+1194 := by
  induction u with
  | nil => decide
  | cons a u ih =>
    cases a <;> simp only [code,Cmd.extra,List.cons_append,List.nil_append,width,Tally.shift,
      Section.size,Section.advance,space,shift,Cmd.space,Cmd.phase,ih.1,ih.2.1,ih.2.2,Nat.add_assoc,true_and] <;> first | exact True.intro | omega

end Rule30.HiddenFollow.Phase.Wander
