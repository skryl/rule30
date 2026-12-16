import Rule30.TrackLyricWestRapidCM

/-! A fixed physical column for the ordinary unedited Queue.
Compare one raw sample to a bit of the fixed blank-header orbit.
The latter depends only on the tap and a residue of the proposed
strobe date. No tape or history enters the calibration. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open Queue (Panel)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000

def time (p : CTS.Program) (i : Nat) := (-(Queue.panel p).tap i).toNat
def column (x : Row) (t : Nat) := run x t 0
def before (i n : Nat) := 2^(i+1)-n%2^(i+1)
def reference (p : CTS.Program) (i n : Nat) :=
  column ((Queue.panel p).stream (before i n)) (time p i)
def project (p : CTS.Program) (i n : Nat) (bit : Bool) := bit ^^ reference p i n

theorem timing (p : CTS.Program) (i : Nat) :
    (Queue.panel p).tap i+↑(time p i)=0 ∧ i+3≤time p i := by
  have b := TrackPairRead.Serial.deep (Queue.panel p) i
  rw [show (Queue.panel p).source=(-2:Int) by rfl] at b
  unfold time
  omega

theorem order (p : CTS.Program) {i j : Nat} (a : i<j) : time p i<time p j := by
  have b := (Queue.panel p).decreasing a
  have := (timing p i).1
  have := (timing p j).1
  omega

theorem cycle (i n : Nat) : before i n+n=2^(i+1)*(n/2^(i+1)+1) := by
  have := Nat.mod_add_div n (2^(i+1))
  have := Nat.mod_lt n (Nat.two_pow_pos (i+1))
  rw [before,Nat.mul_succ]
  omega

theorem align (a : Panel) {u i n : Nat} (h : 2^i ∣ u+n) :
    ∀j>a.tap i,a.stream u j=a.stream (before i n) j := by
  obtain ⟨v,e⟩ := h
  have r := cycle i n
  rw [Nat.pow_succ,Nat.mul_assoc] at r
  intro j l
  have w := a.periodic u i (2*(n/(2^i*2)+1)) j l
  rw [←r,show u+(before i n+n)=before i n+(u+n) by omega,e,a.periodic _ _ _ j l] at w
  exact w.symm

theorem xor (x y : Row) {i : Int} (h : ∀j>i,x j=y j) (r t : Nat) :
    (Ruler.frame x r i ^^ Ruler.frame y r i)=(Ruler.frame x t i ^^ Ruler.frame y t i) := by
  by_cases d : x i=y i
  · have e (j : Int) (l : i≤j) : x j=y j := by
      by_cases f : i=j
      · exact f ▸ d
      exact h _ (by omega)
    rw [Ruler.same e r i (Int.le_refl _),Ruler.same e t i (Int.le_refl _)]
    simp
  have f : Rightmost x y i := ⟨d,h⟩
  exact (show ∀a b c d : Bool,a≠b → c≠d → (a ^^ b)=(c ^^ d) by decide)
    _ _ _ _ (Ruler.front f r).1 (Ruler.front f t).1

theorem restore (p : CTS.Program) {u i n : Nat} (h : 2^i ∣ u+n) :
    let a := Queue.panel p
    project p i n (column (a.stream u) (time p i))=a.after (a.stream u) n (a.tap i) := by
  let a := Queue.panel p
  have b : a.after (a.stream (before i n)) n (a.tap i)=false := by
    rw [a.clock,cycle,Nat.pow_succ,Nat.mul_assoc,a.active]
    exact decide_eq_false (by omega)
  have d := xor _ _ (align a h) (time p i) (a.P*n)
  change (_ ^^ _)= (a.after (a.stream u) n (a.tap i) ^^ a.after (a.stream (before i n)) n (a.tap i)) at d
  rw [b,Bool.xor_false,Ruler.frame,Ruler.frame,show a.tap i+↑(time p i)=0 from (timing p i).1] at d
  exact d

theorem physical (p : CTS.Program) (w : Word) {i n : Nat}
    (h : 2^i ∣ Queue.launch 0 w+n) :
    let a := Queue.panel p
    let x := (Queue.code p).row w
    project p i n (run x (time p i) 0)=run x (a.P*n) (a.tap i+↑(a.P*n)) := by
  dsimp only
  rw [Queue.encoded]
  exact restore p h

end Rule30.TrackLyric.West.Station
