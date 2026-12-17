import Rule30.PentaTollSwiftWakeBinaryCausal

/-!
The overflow alarm is two simultaneous high readings thirteen cells
apart. The observer follows a fixed path with a one-cell variation
behind the moving right edge. It applies the same test every tick.
A continuous one-visit variant holds just once.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Split.Full (carry)
set_option Elab.async false
set_option maxHeartbeats 1500000

def path (t : Nat) : Int := if t%256=5 then ↑t-2 else ↑t-1
def detector (x : Row) (j : Int) := x j=true ∧ x (j+13)=true
def alarm (x : Row) (t : Nat) := detector (run x t) (path t)
def diagnostic (a b d e c : Bool) (n t : Nat) :=
  detector (run (withCarry a b d e c n) t) (path (block n+1+t))

variable {x : Row} {i : Int}

theorem edge {z : Nat} (h : Tracks x i z) (g : z.testBit 0=true) (t : Nat) :
    run x t (i+↑t)=true := by
  have b := h.2 0 (by decide)
  rw [Int.natCast_zero,Int.sub_zero,g] at b
  exact ((Rotor.Front.Pair.Compass.Pulse.dark h.1 t).1).trans b.symm

theorem selected (a b d e : Bool) (n : Nat) :
    alarm (seed a b d e) (block n+5) ↔ carry a b (d && e)=true := by
  have f : ∀ a b d e : Bool,(code a b d e).testBit 0=true := by decide +kernel
  have g := edge (beginning a b d e) (f _ _ _ _) (block n+5)
  rw [alarm,detector,path,if_pos (by unfold block;omega),
    show ↑(block n+5:Nat)-2= ↑(block n)+(3:Int) by omega,
    show ↑(block n)+(3:Int)+13=11+↑(block n+5:Nat) by omega,g,(raw a b d e n).2.2.1]
  simp

theorem ordinary (a b d e : Bool) (t : Nat) :
    alarm (seed a b d e) t ↔ t%256=5 ∧ carry a b (d && e)=true := by
  by_cases r : t%256=5
  · have g := selected a b d e (t/256)
    rw [show block (t/256)+5=t by unfold block;omega] at g
    simp [g,r]
  have q := Stream.clearAfter (clear a b d e) t ((↑t:Int)-1+13) (by omega)
  simp [alarm,detector,path,r,q]

theorem overflow (a b d e : Bool) (t : Nat) :
    alarm (seed a b d e) t ↔ t%256=5 ∧ 4≤(2*a.toNat+d.toNat)+(2*b.toNat+e.toNat) := by
  rw [ordinary,show (carry a b (d && e)=true ↔
      4≤(2*a.toNat+d.toNat)+(2*b.toNat+e.toNat)) by
      cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel]

theorem late (a b d e : Bool) (t : Nat) :
    (∃ u,t≤u ∧ alarm (seed a b d e) u) ↔ 4≤(2*a.toNat+d.toNat)+(2*b.toNat+e.toNat) := by
  constructor
  · rintro ⟨u,_,h⟩
    exact ((overflow _ _ _ _ u).mp h).2
  exact fun h => ⟨block t+5,by unfold block;omega,(overflow _ _ _ _ _).mpr
    ⟨by unfold block;omega,h⟩⟩

theorem comparison (a b d e c : Bool) (n t : Nat) :
    diagnostic a b d e c n t ↔ t%256=4 ∧ carry a b c=true := by
  have h := loaded a b d e c n
  by_cases r : t%256=4
  · have f : ∀ a b d e c : Bool,(input a b d e c).testBit 0=true := by decide +kernel
    have g := edge h (f _ _ _ _ _) t
    have u := (gate a b d e c n (t/256)).2.2.1
    rw [show block (t/256)+4=t by unfold block;omega] at u
    rw [diagnostic,detector,path,if_pos (by unfold block;omega),
      show ↑(block n+1+t:Nat)-2= ↑(block n+block (t/256):Nat)+(3:Int) by unfold block;omega,
      show ↑(block n+block (t/256):Nat)+(3:Int)+13=↑(block n)+12+↑t by unfold block;omega,
      u,g]
    simp [r]
  have v := Stream.clearAfter h.1 t ((↑(block n+1+t:Nat):Int)-1+13) (by omega)
  have g : (block n+1+t)%256≠5 := by unfold block;omega
  simp only [diagnostic,detector,path,if_neg g,v]
  simp [r]

theorem difference (a b d e : Bool) (n t : Nat) :
    (¬(diagnostic a b d e (d && e) n t ↔ diagnostic a b d e (!(d && e)) n t)) ↔
      t%256=4 ∧ a≠b := by
  rw [comparison,comparison]
  by_cases r : t%256=4
  · simp only [r,true_and]
    cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel
  simp [r]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
