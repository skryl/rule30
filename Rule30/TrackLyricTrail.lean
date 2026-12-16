import Rule30.TrackLyricCrossing
import Rule30.TrackLyricPathCM

/-! A late listener may follow the actual changing path for a whole
bounded clip, including an epoch boundary. A fixed number of successive
spatial reads or a bounded-gap detector is covered. -/
namespace Rule30.TrackLyric.Epoch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1100

variable {g : Nat → Int} {w h n : Nat}

theorem within (a : slow g) (p : CTS.Program) (w h : Nat) :
    ∃N : Nat,∀(u v : Word) (n t : Nat),N≤n → 2^n≤t → t+h<2^(n+1) →
      ∃s : Nat,2^n≤s ∧ s+h<2^(n+1) ∧
        trail g w h ((Queue.code p).row u) t=trail g w h ((Queue.code p).row v) s := by
  obtain ⟨N,f⟩ := a (Queue.stop p+w+3)
  refine ⟨N+h+2,fun u v n t l b e => ?_⟩
  let m := (n-2)/2
  let q := 2^(2*m+1)
  have eq : 2^n=2^(n-1)*2 := by
    exact (congrArg (2^·) (show n=n-1+1 by omega)).trans (Nat.pow_succ _ _)
  have depth := f n (by omega)
  have period : q≤2^(n-1) := Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have length : h<2^(n-1) :=
    Nat.lt_trans (by omega) (Nat.lt_two_pow_self (n:=n-1))
  obtain ⟨d,lo,i,j,z⟩ := matchTime q (Queue.stamp p u+t)
    (Queue.stamp p v+2^n) (Nat.two_pow_pos _)
  let s := 2^n+d
  have left : 2^n≤s := Nat.le_add_right _ _
  have right : s+h<2^(n+1) := by unfold s;rw [Nat.pow_succ];omega
  have eqv : scene g w ((Queue.code p).row u) t=scene g w ((Queue.code p).row v) s := by
    rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
    have et := inEpoch b (by omega : t<2^(n+1))
    have es := inEpoch left (by omega : s<2^(n+1))
    exact copies (Three.blank (east p) m) g w _ _ (by rw [et,es])
      (by rw [et];unfold m;omega) ⟨i,j,by unfold s;rw [←Nat.add_assoc (Queue.stamp p v)];exact z⟩
  refine ⟨s,left,right,?_⟩
  funext d k
  rw [inside b e,inside left right,eqv]

theorem allEpochs (a : slow g) (b : growing g) (p : CTS.Program) (u v : Word) (w h : Nat)
    (au : h≤Queue.stamp p u) (av : h≤Queue.stamp p v) :
    ∃N : Nat,∀t : Nat,N≤t.log2 → ∃s : Nat,t.log2=s.log2 ∧
        trail g w h ((Queue.code p).row u) t=trail g w h ((Queue.code p).row v) s := by
  obtain ⟨M,m⟩ := within a p w h
  obtain ⟨A,r⟩ := cross a b p u w h au
  obtain ⟨B,c⟩ := cross a b p v w h av
  refine ⟨M+A+B+1,fun t z => ?_⟩
  have nt : t≠0 := by intro e;subst t;simp at z
  have lo : 2^t.log2≤t := (Nat.le_log2 nt).mp (Nat.le_refl _)
  have hi : t<2^(t.log2+1) := (Nat.log2_lt nt).mp (Nat.lt_succ_self _)
  by_cases q : t+h<2^(t.log2+1)
  · obtain ⟨s,e,l,d⟩ := m u v t.log2 t (by omega) lo q
    exact ⟨s,(inEpoch e (by omega : s<2^(t.log2+1))).symm,d⟩
  exact ⟨t,rfl,by rw [r _ _ (by omega) lo hi (by omega),c _ _ (by omega) lo hi (by omega)]⟩

def recurring (g : Nat → Int) (w h : Nat) (test : Nat → Clip w h → Prop) (x : Row) :=
  ∀cut : Nat,∃t : Nat,cut≤t ∧ test t.log2 (trail g w h x t)

theorem transfer (a : slow g) (b : growing g) (p : CTS.Program) (u v : Word)
    (au : h≤Queue.stamp p u) (av : h≤Queue.stamp p v) (test : Nat → Clip w h → Prop)
    (hit : recurring g w h test ((Queue.code p).row u)) :
    recurring g w h test ((Queue.code p).row v) := by
  obtain ⟨N,r⟩ := allEpochs a b p u v w h au av
  intro cut
  obtain ⟨t,l,y⟩ := hit (2^(cut+N))
  have nt : t≠0 := by have := Nat.two_pow_pos (cut+N);omega
  have k := (Nat.le_log2 nt).mpr l
  obtain ⟨s,eq,z⟩ := r t (by omega)
  have d : s.log2≤s := Nat.log2_le_self _
  exact ⟨s,by omega,by rw [←eq,←z];exact y⟩

theorem ageBound (p : CTS.Program) (u : Word) : u.length≤Queue.stamp p u := by
  have e : u.length≤Queue.body u := by
    induction u with
    | nil => exact Nat.zero_le _
    | cons b u ih => rw [List.length_cons,Queue.body];omega
  have c : 0<(Queue.panel p).P := (Queue.panel p).e.positive (Queue.panel p).i
  have d := Nat.le_mul_of_pos_left (Queue.body u+1) c
  rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul]
  omega

theorem noTrail (a : slow g) (b : growing g) (w h : Nat) (test : Nat → Clip w h → Prop) :
    ¬∀p s,Two.CM.Terminates p s ↔ recurring g w h test (cm p s) := by
  intro r
  obtain ⟨z,l,left,right⟩ := twins h
  let p := Two.CM.example3
  have first := (r p ⟨0,1,h⟩).mp ((Two.CM.example3_result _ _).mpr (by decide))
  have x := transfer a b program (Sender.input p ⟨0,1,h⟩) (Sender.input p ⟨0,0,h⟩)
    (Nat.le_trans l (Nat.le_trans left.length_le (ageBound _ _)))
    (Nat.le_trans l (Nat.le_trans right.length_le (ageBound _ _))) test first
  exact Nat.lt_irrefl 0 ((Two.CM.example3_result _ _).mp ((r _ _).mpr x))

end Rule30.TrackLyric.Epoch
