import Rule30.TrackQuorumDense
import Rule30.TrackQuorumTaps

/-! A free bit on each ray of index 3n+1. One raw sample anywhere
along each chosen ray admits every finite transcript on divergent
Queue starts for the eight-rule tables. -/
namespace Rule30.TrackQuorum.Dense
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def row (p : CTS.Program) (w : Word) := (Queue.code p).row w
def tap (p : CTS.Program) (k : Nat) := (Queue.panel p).tap k
def date (p : CTS.Program) (k : Nat) := (0-tap p k).toNat
def bit (p : CTS.Program) (w : Word) (n t : Nat) :=
  frame (row p w) t (tap p (3*n+1))

variable {p : CTS.Program} {w v u : Word} {n k : Nat}

theorem signed (p : CTS.Program) (k : Nat) : tap p k+↑(date p k)=0 := by
  have a := TrackQuorum.bound p k
  unfold date tap;omega

theorem order (p : CTS.Program) (l : n<k) : date p n<date p k := by
  have a := signed p n
  have b := signed p k
  have c := (Queue.panel p).decreasing l
  unfold tap at *;omega

theorem append (p : CTS.Program) (w : Word) {u : Word} {d m : Nat}
    (h : Queue.body u=2^d*m) (t : Nat) (i : Int)
    (l : tap p (3*w.length+d)+↑t<i) :
    run (row p (w++u)) t i=run (row p w) t i := by
  apply light_cone
  intro j a _
  rw [row,row,Queue.encoded,Queue.encoded,Queue.install,Queue.install,
    Queue.Panel.deck,Queue.Panel.deck,age w h]
  exact (Queue.panel p).periodic _ _ m _ (show tap p (3*w.length+d)<j by omega)

theorem early (p : CTS.Program) (w u : Word) (t : Nat) (i : Int)
    (l : tap p (3*w.length+1)+↑t<i) :
    run (row p (w++u)) t i=run (row p w) t i :=
  append p w (d:=1) (m:=Queue.body u/2) (Queue.twice _).symm _ _ l

theorem prior (p : CTS.Program) (w u : Word) (l : n<w.length) (t : Nat) :
    bit p (w++u) n t=bit p w n t := by
  have v : tap p (3*w.length+1)<tap p (3*n+1) :=
    (Queue.panel p).decreasing (by omega)
  exact early p w u t _ (by omega)

theorem switch (p : CTS.Program) (w : Word) (b : Bool) (u : Word) (t : Nat) :
    bit p (w++b::u) w.length t=(bit p w w.length t ^^ b) := by
  let m := 2+b.toNat+4*Queue.body u
  have e : Queue.body (b::u)=2^1*m := by rw [Queue.body];unfold m;omega
  have a : ∀i>tap p (3*w.length+1),row p (w++b::u) i=row p w i := by
    intro i l
    exact append p w e 0 _ (by omega)
  cases b with
  | false =>
    rw [Bool.xor_false]
    apply Ruler.same _ t _ (Int.le_refl _)
    intro i l
    by_cases z : tap p (3*w.length+1)=i
    · subst i
      rw [row,row,Queue.encoded,Queue.encoded,Queue.install,Queue.install,
        Queue.Panel.deck,Queue.Panel.deck,age w e,tap,(Queue.panel p).stride]
      rw [decide_eq_false (by unfold m;rw [Bool.toNat_false];omega),Bool.xor_false]
    exact a _ (by omega)
  | true =>
    rw [Bool.xor_true]
    apply Bool.eq_not_of_ne
    apply (Ruler.front (j:=tap p (3*w.length+1)) _ t).1
    refine ⟨?_,a⟩
    rw [row,row,Queue.encoded,Queue.encoded,Queue.install,Queue.install,
      Queue.Panel.deck,Queue.Panel.deck,age w e,tap,(Queue.panel p).stride]
    rw [decide_eq_true (by unfold m;rw [Bool.toNat_true];omega),Bool.xor_true]
    simp

theorem onto (p : CTS.Program) (time : Nat → Nat) (want : Nat → Bool) (n : Nat) :
    ∃w : Word,w.length=n ∧ ∀i,i<n → bit p w i (time i)=want i := by
  induction n with
  | zero => exact ⟨[],rfl,fun i l => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨w,l,g⟩ := ih
    let b := bit p w n (time n) ^^ want n
    refine ⟨w++[b],by simp [l],fun i h => ?_⟩
    by_cases y : i=n
    · subst i
      have u := switch p w b [] (time n)
      rw [l] at u
      rw [u]
      unfold b;simp [←Bool.xor_assoc]
    rw [prior p w _ (by omega),g _ (by omega)]

theorem arbitrary (h : Style p) (time : Nat → Nat) (want : Nat → Bool) (n : Nat) :
    ∃w : Word,n≤w.length ∧ w.length≤n+5 ∧ ¬Halts CTS.next CTS.halted (CTS.initial p w) ∧
      ∀i,i<n → bit p w i (time i)=want i := by
  obtain ⟨w,l,g⟩ := onto p time want n
  have a := short w
  refine ⟨w++tail w,by rw [List.length_append];omega,by rw [List.length_append];omega,
    dense h _,fun i b => ?_⟩
  rw [prior p w _ (by omega),g i b]

theorem stationary (h : Style p) (want : Nat → Bool) (n : Nat) :
    ∃w : Word,n≤w.length ∧ w.length≤n+5 ∧ ¬Halts CTS.next CTS.halted (CTS.initial p w) ∧
      ∀i,i<n → run (row p w) (date p (3*i+1)) 0=want i := by
  obtain ⟨w,l,d,a,b⟩ := arbitrary h (fun i => date p (3*i+1)) want n
  refine ⟨w,l,d,a,fun i c => ?_⟩
  have e := b i c
  rwa [bit,frame,signed] at e

end Rule30.TrackQuorum.Dense
