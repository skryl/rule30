import Rule30.CompassBellCrestTempoFieldEffect
import Rule30.CompassQueueFlareFocusPath

/-!
A live high bit is passed into three successive Field gates. The
first pulse enables reading its calibrated copy. The second pulse
writes the resulting control. The final output is low on a hit.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
open Turn (Present path pathStep)
open Five.Stock (flip)

/-- p is the raw polarity of a one. e enables the selected phase. -/
def pad (p e : Bool) : Nat :=
  if p then (if e then 146 else 402) else (if e then 770 else 1794)
def phaseSite (p : Bool) : Nat := if p then 8 else 10
def cargo (p e b : Bool) := 2^11*b.toNat+pad p e
def hit (p e b : Bool) := e && (p==b)
def port (c h : Bool) := 28+2*c.toNat+64*(!h).toNat

theorem size (p e : Bool) : pad p e<2^11 := by cases p <;> cases e <;> decide

theorem switch (p e : Bool) : pad p (!e)=(pad p e ^^^ 2^(phaseSite p)) := by
  cases p <;> cases e <;> decide

theorem prepared (p e b : Bool) :
    let y := (21,2^9*cargo p e b+packet)
    let a := path y 7
    let z := path y 8
    3≤a.1 ∧ a.2%8=5 ∧ 7≤z.1 ∧ z.2%128=port true (hit p e b) := by
  cases p <;> cases e <;> cases b <;> decide +kernel

def final (c h : Bool) (v : Nat) :=
  v.testBit 0=false ∧ v.testBit 1=(!(c && h)) ∧
    issue v=(c != h) ∧ issue (v ^^^ 2)=true

set_option maxHeartbeats 12000000 in
theorem middle (c h : Bool) :
    ∀u : Fin 128,final c h (output (port c h) u.val) := by
  unfold final;cases c <;> cases h <;> decide +kernel

theorem safe (c h : Bool) :
    port c h<128 ∧ port c h%16≠8 ∧ port (!c) h=(port c h ^^^ 2) ∧
      port c (!h)=(port c h ^^^ 64) ∧ (port c h).testBit 6=(!h) :=
  by cases c <;> cases h <;> decide

variable {x : Row} {j : Int} {p e b c h : Bool} {u w : Nat}

theorem change (a : Strip x j w u) (k : Nat) :
    Strip (flip x (j+↑k)) j w (u ^^^ 2^k) := by
  intro i hi
  rw [Five.Stock.flip,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i=k
  · subst k
    simp [a i hi]
  simp [a i hi,l,Ne.symm l]
  omega

theorem capture (a : Strip x (j-9) 9 packet) (r : Strip x j 11 (pad p e)) :
    Strip (run x 7) (j-2) 3 5 ∧
      Strip (run x 8) (j-1) 7 (port true (hit p e (x (j+11)))) := by
  let b := x (j+11)
  have f : Strip x (j+11) 1 b.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change b=_
    cases b <;> rfl
  have g : Strip x (j+11-↑(11:Nat)) 11 (pad p e) := by
    rw [show j+11-↑(11:Nat)=j by omega];exact r
  have l := Pace.join g f (size p e)
  rw [show j+11-↑(11:Nat)=j by omega] at l
  have z : Present x (j-9) 0 (21,2^9*cargo p e b+packet) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=9) a l (by decide)
  obtain ⟨v,y,t,d⟩ := prepared p e b
  have u := pathStep z 7
  have q := pathStep z 8
  rw [Present] at u q
  constructor
  · intro i hi
    have o := (u.trim (m:=3) (q:=5) v y) i hi
    rwa [Ruler.frame,show j-9+↑i+↑(7:Nat)=j-2+↑i by omega] at o
  intro i hi
  have o := (q.trim (m:=7) (q:=port true (hit p e b)) t d) i hi
  rwa [Ruler.frame,show j-9+↑i+↑(8:Nat)=j-1+↑i by omega] at o

theorem isolatedAt (a : Strip (run x 7) (j-2) 3 5) :
    run x 7 (j-1)=false ∧ step (flip (run x 7) (j-1))=flip (run x 8) j := by
  have u := a 0 (by decide)
  have v := a 1 (by decide)
  have w := a 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [show j-2+↑(1:Nat)=j-1 by omega] at v
  rw [show j-2+↑(2:Nat)=j by omega] at w
  exact ⟨v,isolated u w⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
