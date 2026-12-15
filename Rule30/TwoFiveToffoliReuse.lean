import Rule30.TwoFiveToffoliCard

/-! A second operation consumes all three outputs of the first
on the same trajectory. These are five adjacent physical cells.
The nine command rays can test that both controls are low or that
at least one is high, and conjoin the test with the updated bit. -/
namespace Rule30.Two.Feedback.Five.Toffoli
open Rotor.Front (shift)
open Routing Routing.Op Packet Plan.Packed
open Guarded (after)

def reader (any : Bool) : Op := ⟨6,9,if any then 419 else 86,5⟩
def test (any z q c : Bool) := z && ((q || c) == any)
def result (any a c q : Bool) := test any (act a c q) q c
def pair (t : Nat) (any a c : Bool) (y : Row) :=
  make t a c ((reader any).load y)

private def raw (z q c : Bool) : Nat := 18+z.toNat+4*q.toNat+8*c.toNat

private theorem safe (any : Bool) : (reader any).Safe := by
  cases any <;> constructor <;> decide +kernel

variable {x y : Row} {a c any : Bool} {w t : Nat}

private theorem pack (x : Row) (g : x 1=true) (f : x 4=true) :
    Has x 0 5 (raw (x 0) (x 2) (x 3)) := by
  have tab (z q c : Bool) :
      let r := raw z q c
      r.testBit 0=z ∧ r.testBit 1=true ∧ r.testBit 2=q ∧
      r.testBit 3=c ∧ r.testBit 4=true := by decide +revert +kernel
  intro i hi
  obtain ⟨a,b,c,d,e⟩ := tab (x 0) (x 2) (x 3)
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b.trans g.symm
  · exact c
  · exact d
  · exact e.trans f.symm

private theorem check (any z q c : Bool) :
    agree 2 (evolve (join 1 9 (reader any).bits (raw z q c)) 6)
      (2+(test any z q c).toNat)=true := by
  decide +revert +kernel

theorem read (h : Pins x (9+w) ((reader any).load y)) (g : x 1=true) (f : x 4=true) :
    let z := after x 6 9
    Pins z w y ∧ z 0=test any (x 0) (x 2) (x 3) ∧ z 1=true := by
  let u : Row := fun i => if i<0 then (reader any).load y i else x i
  have l : LeftEq u ((reader any).load y) := fun _ hi => if_pos hi
  have eq (i : Int) (lo : -↑(9+w:Nat)≤i) : x i=u i := by
    unfold u
    split
    · exact h i lo (by assumption)
    rfl
  obtain ⟨cmd,k⟩ := readied (safe any) l
  have command : Has x (-9) 9 (reader any).bits :=
    fun i hi => (cmd i hi).trans (eq _ (by change -(↑(9+w:Nat):Int)≤ -(↑(9:Nat):Int)+i;omega)).symm
  have e := (command.append (pack x g f)).after (m:=2) 6 (by decide)
  have r := e.replace (Nat.le_refl _) (check any (x 0) (x 2) (x 3))
  have bits (v : Bool) : (2+v.toNat).testBit 0=v ∧ (2+v.toNat).testBit 1=true :=
    by decide +revert +kernel
  have b := bits (test any (x 0) (x 2) (x 3))
  refine ⟨?_,(r 0 (by decide)).symm.trans b.1,(r 1 (by decide)).symm.trans b.2⟩
  intro i lo hi
  have kv : run u 6 (i+6-9)=y i := k i hi
  rw [after,shift,Ruler.same eq _ _ (by omega),Ruler.frame,
    show i+ -↑(9:Nat)+↑(6:Nat)=i+6-9 by omega,kv]

theorem reuse (h : Pins x (2*t+(9+w)) (pair t any a c y))
    (pos : 0<t) (d : period (9+w) ∣ t) :
    let z := after x (t+6) (2*t+9)
    Trace x t a c ∧ Pins z w y ∧ z 0=result any a c (x 0) ∧ z 1=true := by
  obtain ⟨v,r⟩ := fire h pos d
  have u := read r v.guard v.middle
  dsimp only at u
  rw [Guarded.after_after,v.write,v.copy,v.retained] at u
  exact ⟨v,u⟩

def dual (any a c : Bool) (m : Nat := 0) : Adaptive.Card where
  cells w := 2*delay (9+w) m+9
  ticks w _ := delay (9+w) m+6
  act := result any a c
  make w := pair (delay (9+w) m) any a c
  observed w x := Trace x (delay (9+w) m) a c
  send := by
    intro w x y h _
    rw [Nat.add_assoc] at h
    exact reuse h (delay.pos _ _) ⟨m+1,rfl⟩

end Rule30.Two.Feedback.Five.Toffoli
