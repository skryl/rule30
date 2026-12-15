import Rule30.TwoFiveFromRay
import Rule30.DoubleTapeGeometricPair

/-!
The positive signed command with opening value one exposes its
geometric zero to the left at the speed of the cone. At tick 5911
of that command it is on moving ray 200. Its inverse reaches ray 184
eight ticks later. No lower ray has learned anything about the zero
at that tick. One physical edit changes both that input and the
two-bit arithmetic result.
-/
namespace Rule30.Two.Feedback.Five.ZeroCone
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass (stock)
open Direction (Timer Loaded prepared strike gateWord second)
open Packet Plan.Packed
open Ruler (frame)

def Live (x : Row) (n : Nat) := Timer x n true true false
def test (m : Nat) := strike m+1
def tap (m : Nat) := strike m+9
def edit (x : Row) (m : Nat) := Recurrent.toggle (frame x (test m)) 200

variable {x y : Row} {m n b : Nat}

theorem gate (h : Live x n) (le : m≤n) :
    Has (frame x (strike m)) 184 20 (gateWord true true false (decide (m=n))) := by
  let z := Direction.fill x true true false
  have e (j : Int) (hj : 184≤j) : z j=x j := if_neg (by omega)
  have f : Loaded z n true true false := by
    refine ⟨h.1.copy (fun _ hi => e _ (by omega)),?_⟩
    intro j hi
    by_cases low : j<184
    · exact if_pos low
    exact (e _ (by omega)).trans (h.2 _ (by omega) hi)
  intro i hi
  exact ((f.interface le i hi).symm).trans (Ruler.same e _ _ (by omega))

theorem before (a : Live x n) (c : Live y b) (le : m≤n) (lt : m≤b)
    (low : ∀ i<184, x i=y i) (t : Nat) (ht : t<strike m) (i : Int) (hi : i<201) :
    frame x t i=frame y t i := by
  let z : Row := fun i => if i<184 then x i else prepared true true false i
  have q : Rightmost (shift z 201) (stock 820) (-1) := by
    have e (u : Int) (hu : -1≤u) :
        shift z 201 u=shift (prepared true true false) 201 u := if_neg (by omega)
    have p := prepared.edge true true false
    exact ⟨by rw [e _ (by decide)];exact p.1,fun u hu => (e u (by omega)).trans (p.2 u hu)⟩
  have p (j : Int) (hj : j<201) : x j=z j := by
    unfold z
    split
    · rfl
    exact a.2 _ (by omega) hj
  have q' (j : Int) (hj : j<201) : y j=z j := by
    unfold z
    split
    · exact (low _ (by omega)).symm
    exact c.2 _ (by omega) hj
  unfold strike at ht
  exact (a.1.sameLower q p t (by unfold Direction.count;omega) _ hi).trans
    (c.1.sameLower q q' t (by unfold Direction.count;omega) _ hi).symm

theorem common (a : Live x n) (c : Live y b) (le : m≤n) (lt : m≤b)
    (low : ∀ i<184, x i=y i) (i : Int) (hi : i<202) :
    frame x (strike m) i=frame y (strike m) i := by
  by_cases e : i<184
  · have p := before a c le lt low (strike m-1) (by unfold strike;omega)
    rw [show strike m=strike m-1+1 by unfold strike;omega,Ruler.add,Ruler.add]
    exact light_cone (fun j _ h => p j (by omega))
  have table (g h : Bool) (j : Fin 18) :
      (gateWord true true false g).testBit j.val=(gateWord true true false h).testBit j.val :=
    by decide +revert +kernel
  rw [show i=184+↑(i-184).toNat by omega,←gate a le _ (by omega),←gate c lt _ (by omega)]
  exact table _ _ ⟨(i-184).toNat,by omega⟩

theorem sealed (a : Live x n) (c : Live y b) (le : m≤n) (lt : m≤b)
    (low : ∀ i<184, x i=y i) (i : Int) (hi : i<184) :
    frame x (tap m) i=frame y (tap m) i := by
  rw [tap,Ruler.add,Ruler.add]
  exact light_cone (fun j _ hj => common a c le lt low j (by omega))

theorem edited_low (x : Row) (m : Nat) (i : Int) (hi : i<184) :
    frame (edit x m) 8 i=frame x (tap m) i := by
  rw [show tap m=test m+8 by unfold tap test;omega,Ruler.add]
  apply light_cone
  intro j _ hj
  exact if_neg (by omega : j≠200)

private theorem flip {z : Row} {w : Nat} (a : Has z 184 24 w) :
    Has (Recurrent.toggle z 200) 184 24 (w ^^^ 2^16) := by
  intro i hi
  rw [Nat.testBit_xor,Nat.testBit_two_pow,a i hi,Recurrent.toggle]
  by_cases e : i=16
  · subst i
    simp
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

private def packet (h : Bool) (e : Nat) := join 1 20 (gateWord true true false h) e
private def altered (h : Bool) (e : Nat) := evolve (packet h e) 1 ^^^ 2^16

private theorem table (h : Bool) (e : Fin 64) :
    let w := packet h e.val
    let z := altered h e.val
    let r := evolve z 11
    (evolve w 1).testBit 16=h ∧ (evolve w 9).testBit 0=(!h) ∧
      (evolve z 8).testBit 0=h ∧
      (r.testBit 1).toNat+2*(r.testBit 0).toNat=(if h then 1 else 2) := by
  decide +revert +kernel

theorem read (h : Live x n) (le : m≤n) :
    let hit := decide (m=n)
    frame x (test m) 200=hit ∧ frame x (tap m) 184=(!hit) ∧
      frame (edit x m) 8 184=hit ∧ second (frame (edit x m) 11)=(if hit then 1 else 2) := by
  let e : Fin 64 := ⟨pack (fun i => frame x (strike m) (204+i)) 6,pack_lt _ _⟩
  have z : Has (frame x (strike m)) 204 6 e.val := by
    intro i hi
    simp [e,pack_bit,hi]
  have full : Has (frame x (strike m)) 184 26 (packet (decide (m=n)) e.val) :=
    (gate h le).append z
  have a := full.after (m:=24) 1 (by decide)
  have g : Has (frame x (test m)) 184 24 (evolve (packet (decide (m=n)) e.val) 1) := by
    intro i hi
    rw [a i hi,test,Ruler.add,frame]
    congr 1
    omega
  have b := flip g
  have d := b.after (m:=2) 11 (by decide)
  obtain ⟨v,w,r,s⟩ := table (decide (m=n)) e
  refine ⟨(g 16 (by decide)).symm.trans v,?_,?_,?_⟩
  · rw [tap,Ruler.add]
    exact ((full.after (m:=1) 9 (by decide)) 0 (by decide)).symm.trans w
  · exact ((b.after (m:=1) 8 (by decide)) 0 (by decide)).symm.trans r
  change (run _ 11 (185+↑(11:Nat))).toNat+2*(run _ 11 (184+↑(11:Nat))).toNat=_
  rw [edit,show (185:Int)+↑(11:Nat)=184+↑(11:Nat)+↑(1:Nat) by omega,←d 1 (by decide),
    show (184:Int)+↑(11:Nat)=184+↑(11:Nat)+↑(0:Nat) by omega,←d 0 (by decide)]
  exact s

end Rule30.Two.Feedback.Five.ZeroCone
