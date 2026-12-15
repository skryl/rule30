import Rule30.HiddenTileCurtainGreedy

/-!
Pad only the part that can enter the detector during a handoff.
The complementary pieces below that range make the total width,
crossing time and clock phase independent of all branch choices.
-/
namespace Rule30.HiddenTile.Curtain
open Ruler (frame)
open Pace
open Restart (gap edge Bits)

def budget (n : Nat) := 34*(n+1)
def size (n : Nat) := 195+1140*n+16*budget n
def partner (v : Bits) := controls (v.map (!·))
def both (v : Bits) := controls v++partner v
def padding (n : Nat) := both (grow (size n) (budget n))

theorem pairs (v : Bits) :
    width (controls v)≥54*v.length ∧ width (both v)=132*v.length ∧
    ticks (both v)=116*v.length ∧ offset (both v)=3*v.length := by
  unfold both controls partner
  simp only [controls,width_append,ticks_append,offset_append]
  induction v with
  | nil => exact ⟨by decide,rfl,rfl,rfl⟩
  | cons b v ih =>
    cases b <;> simp only [List.map_cons,List.length_cons,width,ticks,offset,select,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,span,cost,phase] <;> omega

theorem padded (n : Nat) :
    width (padding n)=132*budget n ∧ ticks (padding n)=116*budget n ∧
    offset (padding n)%17=0 := by
  have t := (pairs (grow (size n) (budget n))).2
  rw [(guarded _ _).1] at t
  unfold padding
  exact ⟨t.1,t.2.1,by rw [t.2.2];unfold budget;omega⟩

theorem silent {x : Row} {n : Nat} {extra : List Piece}
    (a : Track x (size n)) (b : Printed (run x (gap (size n))) (size n) (padding n++extra)) :
    ¬Warn x (size n) (-170) := by
  let v := grow (size n) (budget n)
  have l : v.length=budget n := (guarded _ _).1
  have p : Protected (size n) (controls v) := (guarded _ _).2
  have reach : lower (size n) (controls v)≤ -170 := by
    have z := (pairs v).1
    unfold lower entry top size budget at *
    omega
  obtain ⟨c,r,h⟩ : ∃ c r, padding n++extra=(controls v++[select c])++r := by
    change ∃ c r, (controls v++partner v)++extra=(controls v++[select c])++r
    cases e : v with
    | nil => rw [e] at l;simp [budget] at l;omega
    | cons a v =>
      exact ⟨!a,partner v++extra,by simp [partner,controls]⟩
  rw [h] at b
  rintro ⟨t,l,g,j,f⟩
  exact p a b.trim ⟨t,l,g,by omega,f⟩

def part (w : Bits) (s : Nat) := padding w.length++Balance.part w s
def line (k : Nat) (w : Bits) := part w (17*k)
def pieces (k : Nat) (w : Bits) := line k w++Balance.tail
def time (k n : Nat) := 116*budget n+7140*n+1326*k
def port (k n : Nat) : Int := -↑(time k n)
def arrival (w : Bits) := 116*budget w.length+1156+7140*w.length+1326*w.count true

theorem shape (w : Bits) (s : Nat) :
    width (part w s)=132*budget w.length+8280*w.length+78*s ∧
    ticks (part w s)=116*budget w.length+7140*w.length+170*w.count true+68*s ∧
    offset (part w s)%17=0 := by
  have a := padded w.length
  have b := Balance.shape w s
  unfold part
  rw [width_append,ticks_append,offset_append]
  omega

theorem layout (k : Nat) (w : Bits) :
    entry (size w.length)-↑(width (line k w))=port k w.length+158 ∧
    entry (size w.length)-↑(width (pieces k w))=port k w.length-76 := by
  unfold pieces line
  rw [width_append,(shape _ _).1,show width Balance.tail=234 by decide]
  unfold entry top size port time
  omega

theorem covered {k : Nat} {w : Bits} (h : w.count true<k) :
    pieces k w=part w (17*(w.count true+1))++
      (Balance.blanks (17*k-17*(w.count true+1))++Balance.tail) := by
  unfold pieces line part
  rw [List.append_assoc,List.append_assoc]
  exact congrArg (padding w.length++·) (Balance.covered h)

end Rule30.HiddenTile.Curtain
