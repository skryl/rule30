import Rule30.CompassBellCrestScopeFront
import Rule30.CompassBellCrestScopeCap

/-!
A raw pair has one of three recognizable discrepancy words.
At every later comparison before the first alarm its traveling
front has moved one full period per comparison and looks different.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Queue.Flare
open Center.Reverse (word)
open Relay (anchor interval field Cell transport)

variable {x : Row} {n k : Nat} {b c : Bool}

private theorem newBits : ∀ b c, (b || !c)=true →
    let v := word (field b c) 11 8
    v≠124 ∧ (v=120 ∨ v=122 ∨ v=126) := by
  intro b c
  cases b <;> cases c <;> decide

private theorem firstPair (h : Cell x (anchor n) b c) (e : (b || !c)=true) :
    Signature x (anchor n+11) (0=0) := by
  have u := (interval n).1
  have p : (anchor n+11)%143=20 := by omega
  have q : (anchor n+11)%143≠123 := by omega
  have v : word x (anchor n+11) 8=word (field b c) 11 8 := by
    apply sameWord
    intro j l
    rw [h _ (by omega),show anchor n+11+↑j-anchor n=11+↑j by omega]
  have g := newBits b c e
  apply signature (by omega) (.inl p)
  · intro j l
    rw [h _ (by omega),field,if_neg (by omega),if_neg (by omega)]
    exact same (by omega)
  · rw [v,if_neg q];exact g.1
  rw [v,fresh,if_neg q]
  exact iff_of_true g.2 rfl

theorem pulseSignature (h : Cell x (anchor n) b c) (e : (b || !c)=true) (l : k≤n) :
    Signature (run x (286*k)) (anchor (n-k)+11) (k=0) := by
  by_cases a : 0<k
  · have u := (interval n).1
    have v := (interval (n-k)).1
    have r := h.armed.start (h.onset e)
    have g := transport r (11*k-1)
    have z := propagated g (j:=anchor (n-k)+11) (by omega) (by omega) (by omega) a
    rw [←run_add,←run_add,show 11*2+(26*(11*k-1)+4)=286*k by omega] at z
    exact z
  rw [show k=0 by omega,Nat.mul_zero,Nat.sub_zero,run]
  exact firstPair h e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
