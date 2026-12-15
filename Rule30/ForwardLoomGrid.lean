import Rule30.ForwardLoomPivotSimulation

/-! Six alternating runs for the program (10, ε, ε, 01).
Signed counts are used only to do the arithmetic of binary carries.
An admissible tape has nonnegative counts and phase zero or one. -/
namespace Rule30.ForwardLoom.Grid
open Spark.Source (cfg group State atStep program)

structure Runs where
  p : Int
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving DecidableEq, Repr

namespace Runs
variable (x : Runs)

def ok := 0≤x.p ∧ x.p≤1 ∧ 0≤x.a ∧ 0≤x.b ∧ 0≤x.c ∧ 0≤x.d ∧ 0≤x.e ∧ 0≤x.f

def sum := x.a+x.b+x.c+x.d+x.e+x.f

def down : Runs :=
  ⟨(x.p+x.sum)%2,(x.a+1-x.p%2)/2,(x.b+(x.p+x.a)%2)/2,
    (x.c+1-(x.p+x.a+x.b)%2)/2,(x.d+(x.p+x.a+x.b+x.c)%2)/2,
    (x.e+1-(x.p+x.a+x.b+x.c+x.d)%2)/2,(x.f+(x.p+x.a+x.b+x.c+x.d+x.e)%2)/2⟩

def row : State :=
  cfg x.p.toNat
    (group true x.a.toNat++(group false x.b.toNat++(group true x.c.toNat++
      (group false x.d.toNat++(group true x.e.toNat++group false x.f.toNat)))))

theorem preserved (h : x.ok) : x.down.ok := by
  simp only [down,ok] at *;omega

theorem weight (h : x.ok) : 0≤x.sum := by unfold ok at h;unfold sum;omega

theorem width (h : x.ok) : (x.row.tape.length:Int)=2*x.sum := by
  simp only [row,cfg,List.length_append,Spark.Source.groupSize]
  unfold ok at h;unfold sum;omega

private theorem advance (p : Nat) (q a : Int) (u : (p:Int)=q) (ha : 0≤a) (b : Bool) :
    Spark.Source.count p b a.toNat=(if b then (a+1-q%2)/2 else (a+q%2)/2).toNat := by
  cases b <;> simp [Spark.Source.count,Spark.Source.extra] <;> omega

private theorem samePhase (p : Nat) (q : Int) (u : (p:Int)=q) :
    p%2=(q%2).toNat%2 := by omega

private theorem cat {a b c d : List Bool} (p : a=b) (q : c=d) :
    a++c=b++d := by rw [p,q]

theorem one (h : x.ok) : atStep x.row x.row.tape.length=x.down.row := by
  have g : x.row.tape.length=
      2*x.a.toNat+(2*x.b.toNat+(2*x.c.toNat+(2*x.d.toNat+(2*x.e.toNat+2*x.f.toNat)))) := by
    have := x.width h;unfold ok at h;unfold sum at *;omega
  rw [g,row,Spark.Source.add,Spark.Source.sweep]
  simp only [List.append_assoc]
  rw [Spark.Source.add,Spark.Source.sweep]
  simp only [List.append_assoc]
  rw [Spark.Source.add,Spark.Source.sweep]
  simp only [List.append_assoc]
  rw [Spark.Source.add,Spark.Source.sweep]
  simp only [List.append_assoc]
  rw [Spark.Source.add,Spark.Source.sweep]
  simp only [List.append_assoc]
  rw [Spark.Source.sweep]
  simp only [List.append_assoc,row]
  obtain ⟨p,_,a,b,c,d,e,f⟩ := h
  have hp := Int.toNat_of_nonneg p
  have ha := Int.toNat_of_nonneg a
  have hb := Int.toNat_of_nonneg b
  have hc := Int.toNat_of_nonneg c
  have hd := Int.toNat_of_nonneg d
  have he := Int.toNat_of_nonneg e
  have hf := Int.toNat_of_nonneg f
  apply Eq.trans (Spark.Source.same (q:=x.down.p.toNat) _ _)
  · apply congrArg (cfg _)
    repeat' apply cat
    all_goals apply congrArg (group _)
    all_goals simp only [down]
    all_goals
      first
      | apply advance _ _ _ _ _ true
      | apply advance _ _ _ _ _ false
    all_goals first | assumption | simp only [Int.natCast_add,hp,ha,hb,hc,hd,he,hf]
  · apply samePhase
    simp only [Int.natCast_add,hp,ha,hb,hc,hd,he,hf,sum,Int.add_assoc]

end Runs
end Rule30.ForwardLoom.Grid
