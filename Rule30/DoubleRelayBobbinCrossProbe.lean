import Rule30.DoubleRelayBobbinCrossSelector
import Rule30.DoubleRelayBobbinCrossBanks

/-! The multiplier is present in two generated head bits, not only
in the phase variable. In Y, read one symbol beyond the single-copy
extent. In the newly written A bank, do the same. A low bit consumes
a zero in a different record. A high bit performs another real write. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def probeY (s : State) := 8*s.x+4*right s+1
def probeX (s : State) := ticks s+4*s.x+2
def Head (s : State) (t : Nat) (b : Bool) :=
  (iterateSource CTS.next (first free s) t).tape.head?=some b

private theorem atHead (p : Bool) (w a v : Word) (b : Bool) (t : Nat)
    (l : a.length=t) (e : w=a++b::v) :
    (iterateSource CTS.next (atPhase free p w) t).tape.head?=some b := by
  subst t w
  have h := Code.passBy (p:=program free) (slot p) a (b::v)
  rw [atPhase,h]
  rfl

private theorem copies3 (w : Word) (x : Nat) (h : 0<x) :
    copies w (3*x)=copies w x++(w++copies w (2*x-1)) := by
  conv => rhs;arg 2;rw [←copies]
  rw [←join,show x+(2*x-1+1)=3*x by omega]

theorem yBit (s : State) (a : Whole s) (x : 0<s.x) (y : 0<s.y) :
    Head s (probeY s) s.p := by
  cases p : s.p
  · have h : right s=s.y := by simp [right,p,scale]
    have m : (mid free s).x=s.x := by simp [mid,p,scale]
    have e : secondWord (mid free s)=A++
        (copies A (s.x-1)++copies B (mid free s).y) := by
      rw [secondWord,m,←List.append_assoc,←copies,show (s.x-1).succ=s.x by omega]
    rw [Head,probeY,h,←ticks,Code.plus,middle,second,e]
    exact atHead _ _ [false] _ _ _ rfl rfl
  have z : s.y=3*right s := by simpa [Whole,p,scale] using a
  have h : 0<right s := by omega
  rw [Head,first,firstWord,z,copies3 Y _ h]
  refine atHead _ _ (copies X s.x++copies Y (right s)++[false])
    ([false,false]++copies Y (2*right s-1)) _ _ ?_ ?_
  · simp only [List.length_append,copies.length]
    rfl
  simp only [List.append_assoc]
  rfl

theorem xBit (s : State) (x : 0<s.x) (y : 0<s.y) :
    Head s (probeX s) s.p := by
  rw [Head,probeX,Nat.add_assoc,Code.plus,middle,second,secondWord]
  have m : 0<(mid free s).y := by simp [mid,expand];omega
  cases p : s.p
  · have e : (mid free s).x=s.x := by simp [mid,p,scale]
    have f : copies B (mid free s).y=B++copies B ((mid free s).y-1) := by
      rw [←copies,show ((mid free s).y-1).succ=(mid free s).y by omega]
    rw [e,f]
    refine atHead _ _ (copies A s.x++[false,false])
      ([true,false,false,false,false]++copies B ((mid free s).y-1)) _ _ ?_ ?_
    · rw [List.length_append,copies.length];rfl
    rw [List.append_assoc]
    rfl
  have e : (mid free s).x=3*s.x := by simp [mid,p,scale,free]
  rw [e,copies3 A _ x]
  refine atHead _ _ (copies A s.x++[false,false])
    ([false]++copies A (2*s.x-1)++copies B (mid free s).y) _ _ ?_ ?_
  · rw [List.length_append,copies.length];rfl
  simp only [List.append_assoc]
  rfl

theorem ordered (s : State) (x : 0<s.x) (y : 0<s.y) :
    probeY s<probeX s ∧ probeX s<cost free s := by
  have q : right s≤s.y := Nat.div_le_self _ _
  have r : s.x≤(mid free s).x := by
    cases h : s.p <;> simp [mid,h,scale,free] <;> omega
  have z : 0<(mid free s).y := by simp [mid,expand];omega
  unfold probeY probeX cost ticks
  omega

theorem liveState (x y k : Nat) (a : 0<x) (b : 0<y) :
    let s := state free (pair x y) k
    Whole s ∧ 0<s.x ∧ 0<s.y := by
  have g := growth (pair x y) k
  have z : 0<2^k := Nat.pow_pos (by decide)
  refine ⟨?_,Nat.lt_of_lt_of_le (Nat.mul_pos z a) g.1,Nat.lt_of_lt_of_le (Nat.mul_pos z b) g.2⟩
  cases k with
  | zero => simp [state,pair,Whole,right,scale]
  | succ k => rw [successor];exact whole _

theorem observe (x y k : Nat) (a : 0<x) (b : 0<y) :
    let s := pair x y
    let u := state free s k
    let t := clock free s k
    Head s (t+probeY u) u.p ∧ Head s (t+probeX u) u.p ∧
      t+probeY u<t+probeX u ∧ t+probeX u<clock free s (k+1) := by
  dsimp only
  obtain ⟨w,l,r⟩ := liveState x y k a b
  have p := ordered _ l r
  rw [Head,Head,Code.plus,Code.plus,reached,total]
  exact ⟨yBit _ w l r,xBit _ l r,Nat.add_lt_add_left p.1 _,Nat.add_lt_add_left p.2 _⟩

end Rule30.DoubleRelay.Bobbin.Cross
