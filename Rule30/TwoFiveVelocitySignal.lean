import Rule30.TwoFiveVelocitySense

/-! The collision writes the signed register and then sends a
guarded bit to its left. The same lower preparation suffices
for both profiles, through any prescribed finite width. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Packet Plan.Packed
open Ruler (frame)

def digit (inv : Bool) : Nat := if inv then 2 else 3
def fixed (inv : Bool) := join 1 2 (digit inv) (word false true true)
def code (inv q : Bool) := join 1 21 (fixed inv) q.toNat
def front (inv q : Bool) := (if q then 4 else 20) + digit inv

structure Contact (x : Row) (inv q : Bool) : Prop where
  fit : Has x 182 21 (fixed inv)
  signal : x 203=q
  extra : q=false → x 204=true

variable {x y : Row} {inv q : Bool} {w : Nat}

theorem Sense.contact (a : Sense x false true true q) (h : Has x 182 2 (digit inv)) :
    Contact x inv q := ⟨h.append a.fit,a.signal,a.extra⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem write5 (inv q : Bool) (s : Fin 128) (h : q=false → s.val.testBit 0=true) :
    agree 5 (Packet.evolve (join 1 22 (code inv q) s.val) 12) (front inv q)=true := by
  cases inv <;> cases q <;> decide +revert

theorem Contact.after (a : Contact x inv q) : Has (frame x 12) 182 5 (front inv q) := by
  let s := Center.Reverse.word x 204 7
  have hs : s<128 := Center.Reverse.short ..
  have f : Has x 203 1 q.toNat := by
    intro i hi
    rw [show i=0 by omega]
    change _=x 203
    rw [a.signal];cases q <;> decide
  have g : Has x 204 7 s := fun _ hi => Center.word_bit _ _ hi
  have e := ((a.fit.append f).append g).after (m:=5) 12 (by decide)
  have z : q=false → s.testBit 0=true := fun h => (g 0 (by decide)).trans (a.extra h)
  have ok := e.replace (Nat.le_refl _) (write5 inv q ⟨s,hs⟩ z)
  intro i hi
  rw [frame,show (182:Int)+i+↑(12:Nat)=182+↑(12:Nat)+i by omega]
  exact ok i hi

theorem Contact.send (a : Contact x inv q) :
    frame x 14 182=(inv ^^ q) ∧ frame x 14 183=true := by
  let b := frame x 12 187
  have g : Has (frame x 12) 187 1 b.toNat := by
    intro i hi
    rw [show i=0 by omega]
    change _=b
    cases b <;> decide
  have tab (u v w : Bool) :
      let z := Packet.evolve (join 1 5 (front u v) w.toNat) 2
      z.testBit 0=(u ^^ v) ∧ z.testBit 1=true := by decide +revert +kernel
  have f := (a.after.append g).after (m:=2) 2 (by decide)
  rw [show 14=12+2 by decide,Ruler.add]
  exact ⟨(f 0 (by decide)).symm.trans (tab inv q b).1,
    (f 1 (by decide)).symm.trans (tab inv q b).2⟩

private def strip (inv : Bool) (b z : Nat) :=
  join 1 3 b (join 1 21 (fixed inv) z)

private theorem independent (inv : Bool) (b z : Fin 8) :
    agree 3 (Packet.evolve (strip inv b.val z.val) 12)
      (Packet.evolve (strip inv b.val 0) 12)=true := by
  decide +revert

private theorem cleaned (a : Has x 182 21 (fixed inv)) (b : Nat) (hb : b<8)
    (k : Has x 179 3 b) :
    Has (frame x 12) 179 3 (Packet.evolve (strip inv b 0) 12) := by
  let s := Center.Reverse.word x 203 3
  have hs : s<8 := Center.Reverse.short ..
  have g : Has x 203 3 s := fun _ hi => Center.word_bit _ _ hi
  have e := (k.append (a.append g)).after (m:=3) 12 (by decide)
  have ok := e.replace (Nat.le_refl _) (independent inv ⟨b,hb⟩ ⟨s,hs⟩)
  intro i hi
  rw [frame,show (179:Int)+i+↑(12:Nat)=179+↑(12:Nat)+i by omega]
  exact ok i hi

private theorem early (a : Has x 182 21 (fixed inv)) (b : Has y 182 21 (fixed inv))
    (same : ∀ k, 182-(w:Int)≤k → k<182 → x k=y k)
    (j : Int) (lo : 182-(w:Int)≤j) (hi : j<182) :
    frame x 12 j=frame y 12 j := by
  by_cases small : j<179
  · apply light_cone
    intro k low top
    by_cases lt : k<182
    · exact same _ (by omega) lt
    rw [show k=182+↑(k-182).toNat by omega,←a _ (by omega),←b _ (by omega)]
  let z : Row := fun i => if i<j then x i else y i
  have v : Has z 182 21 (fixed inv) :=
    fun i hh => (b i hh).trans (if_neg (by omega)).symm
  let t := Center.Reverse.word x 179 3
  have ht : t<8 := Center.Reverse.short ..
  have l : Has x 179 3 t := fun _ hh => Center.word_bit _ _ hh
  have r : Has z 179 3 t := by
    intro i hi
    rw [l _ hi]
    unfold z
    split
    · rfl
    exact same _ (by omega) (by omega)
  have eq := ((cleaned a t ht l) (j-179).toNat (by omega)).symm.trans
    ((cleaned v t ht r) _ (by omega))
  rw [show (179:Int)+↑(j-179).toNat=j by omega] at eq
  exact eq.trans (Ruler.same (x:=z) (y:=y) (a:=j) (fun _ hj => if_neg (by omega)) _ _ (by omega))

theorem Contact.clean {s : Bool} (a : Contact x inv q) (b : Contact y inv s)
    (same : ∀ k, 182-(w:Int)≤k → k<182 → x k=y k)
    (j : Int) (lo : 182-(w:Int)≤j) (hi : j<182) :
    frame x 14 j=frame y 14 j := by
  rw [show 14=12+2 by decide,Ruler.add,Ruler.add]
  apply light_cone
  intro k low top
  by_cases lt : k<182
  · exact early a.fit b.fit same k (by omega) lt
  rw [show k=182+↑(k-182).toNat by omega,←a.after _ (by omega),←b.after _ (by omega)]
  have sameBits (a b c : Bool) (r : Fin 4) :
      (front a b).testBit r.val=(front a c).testBit r.val := by decide +revert +kernel
  exact sameBits inv q s ⟨(k-182).toNat,by omega⟩

end Rule30.Two.Feedback.Five.Arrival
