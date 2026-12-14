import Rule30.CompassProbeLoad

/-!
A concrete delayed XOR. The source at physical site 435 is
written at tick 453. Its literal value is visible again at tick
1026 and controls the later update at tick 1029.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe.Example
open Ruler
open Four (sweep)
open Switch (Strip)

def base (b c : Bool) := 0x739ce7 - 128*b.toNat - 32*c.toNat

theorem loaded (b c : Bool) : Strip (trial 4 6 b c) (-25) (base b c) := by
  intro i
  by_cases h : i<25
  · exact (show ∀ d e : Bool, ∀ k : Fin 25,
      trial 4 6 d e (-25+k.val)=(base d e).testBit k.val by
      decide +kernel) b c ⟨i,h⟩
  have a : base b c<2^i := Nat.lt_of_lt_of_le
    (show base b c<2^25 by cases b <;> cases c <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [trial.only _ _ _ _ _ (by unfold loc;omega) (by unfold loc;omega),
    seed,if_neg (by omega),Nat.testBit_lt_two_pow a]

private def strip (v : Nat) : Row := fun j => v.testBit (j+25).toNat

private theorem region {x : Row} {w : Nat} (h : Strip x (-25) w) (j : Int)
    (hj : -25≤j) : x j=strip w j := by
  have q := h (j+25).toNat
  rw [show (-25:Int)+↑(j+25).toNat=j by omega] at q
  exact q

private theorem detect {x : Row} {w d : Nat} (h : Strip x (-25) w) (l : d≤11)
    (mark : strip w (loc d)=(!rail (loc d)))
    (prior : ∀ i : Fin 25, loc d< -25+(i.val:Int) →
      strip w (-25+i.val)=rail (-25+i.val)) : Lead x d := by
  refine ⟨(region h _ (by unfold loc;omega)).trans mark,?_⟩
  intro j lo hi
  obtain ⟨i,rfl⟩ : ∃ i : Fin 25, j= -25+↑i.val :=
    ⟨⟨(j+25).toNat,by unfold loc at lo;omega⟩,by simp;unfold loc at lo;omega⟩
  exact (region h _ (by omega)).trans (prior i lo)

private theorem choose {x : Row} {w d : Nat} (h : Strip x (-25) w) (l : d≤9) :
    target x d=target (strip w) d := by
  rw [target,offset,region h _ (by unfold loc;omega),
    region h (loc d-1) (by unfold loc;omega),region h (loc d-2) (by unfold loc;omega)]
  rfl

set_option maxRecDepth 8000 in
private theorem early : Strip (launch seed 14) (-25) 0x7398e0 := by
  have g := (loaded false false).after (32*14)
  rw [show sweep 1 (base false false) (32*14)=0x7398e0 by decide +kernel] at g
  exact g

set_option maxRecDepth 8000 in
private theorem late : Strip (launch seed 32) (-25) 0x739ce2 := by
  have g := (loaded false false).after (32*32)
  rw [show sweep 1 (base false false) (32*32)=0x739ce2 by decide +kernel] at g
  exact g

set_option maxRecDepth 8000 in
private theorem active : Strip (launch (arm 4 true) 32) (-25) 0x739c65 := by
  have g := (loaded true false).after (32*32)
  rw [show sweep 1 (base true false) (32*32)=0x739c65 by decide +kernel] at g
  exact g

theorem bridge : Transfer 14 1 4 32 9 11 6 := by
  have a := detect (d:=1) early (by decide) (by decide) (by decide)
  have b := detect (d:=9) late (by decide) (by decide) (by decide)
  have t := transfer a b (s:=4) (by decide)
    (by rw [choose early (by decide)];decide) (by decide)
  rw [choose late (by decide),choose active (by decide)] at t
  exact t

private def altered (b c : Bool) := (sweep 1 (base b c) 453) ^^^ 128

private theorem replacement (b c : Bool) :
    Strip (Switch.flip (run (trial 4 6 b c) 453) 435) 428 (altered b c) := by
  intro i
  have q := (loaded b c).after 453 i
  rw [frame,show (-25:Int)+↑i+↑(453:Nat)=428+i by omega] at q
  rw [Switch.flip,altered,Nat.testBit_xor,q,
    show (128:Nat)=2^7 by decide,Nat.testBit_two_pow]
  by_cases hi : i=7
  · subst i;simp
  simp [hi,Ne.symm hi,show (428:Int)+i≠435 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem verified : ∀ b c : Bool,
    (sweep 1 (base b c) 448).testBit 7=(!b) ∧
    (sweep 1 (base b c) 453).testBit 7=b ∧
    (sweep 1 (base b c) 1024).testBit 5=(!c) ∧
    (sweep 1 (base b c) 1026).testBit 7=b ∧
    (sweep 1 (base b c) 1029).testBit 5=((!c) ^^ b) ∧
    (sweep 1 (altered b c) 571).testBit 5=(!c) ∧
    (sweep 1 (altered b c) 573).testBit 7=(!b) ∧
    (sweep 1 (altered b c) 576).testBit 5=((!c) ^^ (!b)) := by decide +kernel

theorem literal (b c : Bool) :
    let x := code.row (program 4 6 b c)
    let y := Switch.flip (run x 453) 435
    run x 448 430=(!b) ∧ run x 453 435=b ∧
    run x 1024 1004=(!c) ∧ run x 1026 1008=b ∧
    run x 1029 1009=((!c) ^^ b) ∧
    run y 571 1004=(!c) ∧ run y 573 1008=(!b) ∧ run y 576 1009=((!c) ^^ (!b)) := by
  dsimp only
  rw [trial.input (by decide)]
  obtain ⟨a,g,f,r,t,u,v,w⟩ := verified b c
  have e := (loaded b c).after
  have h := (replacement b c).after
  exact ⟨(e 448 7).trans a,(e 453 7).trans g,(e 1024 5).trans f,(e 1026 7).trans r,
    (e 1029 5).trans t,(h 571 5).trans u,(h 573 7).trans v,(h 576 5).trans w⟩

end Rule30.Rotor.Front.Pair.Compass.Probe.Example
