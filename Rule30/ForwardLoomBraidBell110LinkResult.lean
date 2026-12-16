import Rule30.ForwardLoomBraidBell110LinkCone

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def east (a : Bool) : Row := fun j => (bits a).testBit j.toNat
def seed (a : Bool) := entry (east a)

theorem oneCell (i : Int) : seed true i ≠ seed false i ↔ i=45 := by
  by_cases h : i<0
  · simp only [seed,entry,if_pos h]
    split <;> simp <;> omega
  rw [seed,seed,entry,entry,if_neg (by omega),if_neg h,if_neg (by omega),if_neg h,east,east]
  by_cases l : i<54
  · have a : ∀k : Fin 54,
        (bits true).testBit k.val ≠ (bits false).testBit k.val ↔ k.val=45 := by decide +kernel
    exact (a ⟨i.toNat,by omega⟩).trans (by dsimp;omega)
  have z (b : Bool) : (bits b).testBit i.toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by cases b <;> decide : bits b<2^54) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [z,z]
  simp;omega

theorem begins (a : Bool) : Station (seed a) false := start _

theorem firstRead (a : Bool) : Has (face (seed a)) 0 10089 (leg1 a) := by
  have z : Has (seed a) 0 (10061+10089) (bits a) := by
    intro i _
    rw [seed,entry,if_neg (by omega),if_neg (by omega),east,Int.zero_add]
    simp
  exact ((begins a).upper (m:=10089) z).replace (by decide) (leg1OK _)

theorem passed (a : Bool) : read (face (seed a))=false := by
  have e : ∀a : Bool,mux ((leg1 a).testBit 2) ((leg1 a).testBit 3) ((leg1 a).testBit 4)=false :=
    by decide +kernel
  have h := firstRead a
  change mux (face (seed a) (0+↑(2:Nat))) (face (seed a) (0+↑(3:Nat)))
      (face (seed a) (0+↑(4:Nat)))=false
  rw [←h 2 (by decide),←h 3 (by decide),←h 4 (by decide),e]

theorem later (a : Bool) : Station (run (seed a) period) true :=
  (begins a).again (passed a)

theorem again (a : Bool) : Has (run (seed a) period) 0 (10061+10) (half a) :=
  ((begins a).returned (firstRead a)).replace (by decide) (resetOK _)

theorem lastRead (a : Bool) : Has (face (run (seed a) period)) 0 10 (leg2 a) :=
  ((later a).upper (m:=10) (again a)).replace (by decide) (leg2OK _)

theorem admitted (a : Bool) : read (face (run (seed a) period))=a := by
  have e : ∀a : Bool,mux ((leg2 a).testBit 2) ((leg2 a).testBit 3) ((leg2 a).testBit 4)=a :=
    by decide +kernel
  have h := lastRead a
  change mux (face _ (0+↑(2:Nat))) (face _ (0+↑(3:Nat))) (face _ (0+↑(4:Nat)))=a
  rw [←h 2 (by decide),←h 3 (by decide),←h 4 (by decide),e]

theorem coupled (a : Bool) : Coupled (seed a) a :=
  paired (begins a) (passed a) (admitted a)

theorem physical (a : Bool) (t : Nat) :
    (alarm (seed a) t ↔ t=21479 ∧ a=true) ∧ (mark (seed a) t ↔ t=21479 ∧ a=true) :=
  ⟨(coupled a).spatial t,(coupled a).vertical t⟩

theorem flag : Has (run (seed true) 20134) 9 4 6 := by
  intro i l
  have u := lastRead true (3+i) (by omega)
  rw [face,←run_add,view,show (6:Int)+(0+↑(3+i:Nat))=9+↑i by omega] at u
  have a : ∀k : Fin 4,(6:Nat).testBit k.val=(leg2 true).testBit (3+k.val) := by decide
  exact (a ⟨i,l⟩).trans u

theorem precursor : Has (run (seed true) 20130) 8 5 19 := by
  have r := (((later true).launch (m:=10) (again true)).after 9046 (m:=18) (by decide)).replace
    (by decide) (earlyOK true)
  intro i l
  have z := r (6+i) (by omega)
  rw [active,view_run,←run_add,←run_add,view,
    show (-818:Int)+(-8226+↑(9046:Nat)+↑(6+i:Nat))=8+↑i by omega] at z
  have a : ∀k : Fin 5,(19:Nat).testBit k.val=(inter true).testBit (6+k.val) := by decide
  exact (a ⟨i,l⟩).trans z

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
