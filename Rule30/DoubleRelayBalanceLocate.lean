import Rule30.DoubleRelayBalanceInput

/-!
The stationary east search locates the bank without the elapsed
time. At a live instruction and at its exit the marker position
also supplies the currently represented X, including zero.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler
open Contact (aim distance center)

variable {x u : Row} {r k : Nat}

theorem Dock.locate (h : Dock x u r) (ok : 512*r+2≤k) :
    distance (Contact.place x r) k=512*r ∧ center (Contact.place x r) k=x := by
  have z : distance (Contact.place x r) k=512*r := by
    apply Contact.find
    · rw [Contact.place,show 20+↑(512*r:Nat)+512*(r:Int)=aim r by unfold aim;omega,h.front.one]
    · intro i hi
      exact h.front.blank _ (by omega) (by unfold aim;omega)
    omega
  refine ⟨z,?_⟩
  funext j
  rw [center,Contact.offset,z,if_neg (by omega),Contact.place,show j+-↑(512*r:Nat)+512*(r:Int)=j by omega]

private theorem endBits {a b : Bool} (h : Packet.Has x (-2) 70 (Contact.window a b true)) :
    run x 2 20=false ∧ run x 2 21=false ∧ run x 2 22=true := by
  have t := h.after (m:=23) 2 (by decide)
  rw [←show (Packet.evolve (Contact.window a b true) 2).testBit 20=run x 2 20
        from t 20 (by decide),
      ←show (Packet.evolve (Contact.window a b true) 2).testBit 21=run x 2 21
        from t 21 (by decide),
      ←show (Packet.evolve (Contact.window a b true) 2).testBit 22=run x 2 22
        from t 22 (by decide)]
  cases a <;> cases b <;> decide +kernel

theorem Dock.last (h : Dock x u 0) (ok : 2≤k) :
    distance (run (Contact.place x 0) 2) k=2 := by
  rw [show Contact.place x 0=x by funext j;simp [Contact.place]]
  obtain ⟨a,b,c⟩ := endBits h.window
  apply Contact.find c _ ok
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact a
  exact b

theorem Dock.more (h : Dock x u (r+1)) (ok : 512*(r+1)+2≤k) :
    distance (run (Contact.place x (r+1)) 2) k=512*r+510 := by
  have v := h.front.many 2 (by unfold aim;omega)
  apply Contact.find
  · rw [Contact.beforePlace,show 20+↑(512*r+510:Nat)+512*↑(r+1:Nat)-↑(2:Nat)=
      aim (r+1)-2*↑(2:Nat) by unfold aim;omega,v.one]
  · intro i hi
    rw [Contact.beforePlace,v.blank _ (by omega) (by unfold aim;omega)]
  omega

theorem Dock.locateExit (h : Dock x u r) (ok : 512*r+2≤k) :
    distance (run (Contact.place x r) 2) k/512=r-1 ∧
    center (run (Contact.place x r) 2) k=frame x 2 := by
  have g : Contact.offset (run (Contact.place x r) 2) k=2-512*(r:Int) := by
    rw [Contact.offset]
    cases r
    · rw [h.last ok,if_pos rfl];omega
    rw [h.more ok,if_neg (by omega)];omega
  constructor
  · cases r
    · rw [h.last ok]
    rw [h.more ok];omega
  funext j
  rw [center,g,Contact.beforePlace,show j+(2-512*(r:Int))+512*(r:Int)-↑(2:Nat)=j by omega]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
