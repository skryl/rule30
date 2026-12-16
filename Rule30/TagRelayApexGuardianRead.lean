import Rule30.TagRelayApexGuardianFlight

/-! Fixed taps on the returning 38-cell message still decode the
compiled head, read the appendant and recognize a complete erasure. -/
namespace Rule30.TagRelay.Apex.Guardian
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Siren (position)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (flag encode)
open HiddenTile.Fir (view)
set_option maxHeartbeats 3000000

def sample (x : Row) (e : Faults) (n : Nat) (j : Nat) :=
  if j<38 then trial x e (visit*n+16782) (144+↑j) else false

def flagBit (q : Nat → Bool) := q 5 && q 3
def head (q : Nat → Bool) : Word :=
  if q 30 then [q 14,flagBit q,flagBit q,false] else []
def appendant (q : Nat → Bool) : Word :=
  if q 37 then encode [true,false] else if q 14 then flag
  else if flagBit q then flag++flag else []
def erased (q : Nat → Bool) := q 13 && q 2

variable {x : Row} {i : Nibble}

theorem table (i : Nibble) (a : Mode) (h : i∈Siren.labels) :
    let q := Siren.expected (arriving i a)
    head q=Siren.Source.consumed i ∧ appendant q=Siren.Source.emitted i ∧
    (erased q=true ↔ i=5 ∧ a=.blank) ∧
    (q 34=true ↔ i=Siren.queued) ∧
    q 14=(Siren.Source.consumed i).head?.getD false ∧
    (arriving i a=5 ↔ i=5 ∧ a≠.blank) :=
  by cases a <;> decide +revert +kernel

theorem readings (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (n : Nat) :
    sample x e n=Siren.expected (arriving (position i n) (e n)) := by
  have a := message (boundary g h e n) (Siren.Source.invariant h n).label (e n)
  funext j
  rw [sample,Siren.expected]
  split
  · have d := a _ ‹j<38›
    rw [view,Int.zero_add,←after x e n (by decide)] at d
    exact d.symm
  rfl

theorem read (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults) (n : Nat) :
    let q := sample x e n
    let c := Siren.Source.current i n
    head q=c.tape.take 4 ∧
    (Siren.Source.current i (n+1)).tape=c.tape.drop 4 ++ appendant q ∧
    (erased q=true ↔ c.tape.take 4=flag ∧ e n=.blank) ∧
    (q 34=true ↔ c.tape=encode [false] ++ flag) ∧
    q 14=c.tape.head?.getD false := by
  have a := Siren.Source.invariant h n
  obtain ⟨b,d,f,p,r,_⟩ := table _ (e n) a.label
  dsimp only
  rw [readings g h,b,d,f,p,r,Siren.stored a,Siren.flag_iff h,a.front,←a.front]
  have w : Siren.Source.current i (n+1)=
      Rotor.Front.Pair.Compass.Siren.after (Siren.Source.current i n) 4 := by
    rw [Siren.Source.current,Siren.Source.current,Nat.mul_succ,Rotor.Front.Pair.Compass.Siren.add]
  rw [w,a.pop]
  have u (v : Word) : (v.take 4).head?=v.head? := by cases v <;> rfl
  simp only [u,and_self,iff_self,eq_self]

theorem changed (g : Prepared x i) (h : i∈Siren.Source.seeds) (e : Faults)
    (n : Nat) (j : Int) :
    trial x e (visit*n+2066) j≠generated x e n j ↔
      (Siren.Source.current i n).tape.take 4=flag ∧
        ((e n≠.pass ∧ j= -876) ∨ (e n=.blank ∧ j= -875)) := by
  rw [cleared,clear,Siren.flag_iff h]
  split
  · rename_i p
    rw [and_iff_left p]
    rcases p with ⟨_,rfl⟩|⟨_,rfl⟩
    · have b := (emission g h e n 1 (by decide)).symm
      rw [show (-877:Int)+↑(1:Nat)= -876 by decide] at b
      rw [b]
      by_cases q : position i n=5 <;> simp [q] <;> decide
    have b := (emission g h e n 2 (by decide)).symm
    rw [show (-877:Int)+↑(2:Nat)= -875 by decide] at b
    rw [b]
    by_cases q : position i n=5 <;> simp [q] <;> decide
  simp [‹¬_›]

end Rule30.TagRelay.Apex.Guardian
