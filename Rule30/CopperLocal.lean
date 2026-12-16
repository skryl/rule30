import Rule30.CopperEncore

/-! A recognizable finite sender can have the expected packet at
each downstream position in a prescribed finite list, with the
correct first hit relative to its local start. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

variable {x : Row} {r : Int} {W T U V n : Nat}

theorem chain (a : Movie x r W T U) (b : Movie x r W V U) :
    Movie x r W T V :=
  fun t i l => (a t i l).trans (b t i l).symm

def Local (x : Row) (d : Int) (W : Nat) (b : Bool) :=
  (∀ i : Nat, i≤W → x (d-↑i)=ground 4 i) ∧
  Has x (d+1) 30 Coupler.stock ∧ x (d+31)=(!b)

theorem seen {b : Bool} (h : Movie x r W T U)
    (u : Coupler.Panel (run x U) (port r U)) (v : run x U (port r U+31)=(!b)) :
    Local (run x T) (port r T) W b := by
  refine ⟨?_,?_,(h 0 31 (by omega)).trans v⟩
  · intro i e
    rw [Int.sub_eq_add_neg]
    exact (h 0 (-(i:Int)) (by omega)).trans (by rw [←Int.sub_eq_add_neg];exact u.1 i)
  intro i e
  rw [Int.add_assoc]
  exact (u.2 i e).trans (by rw [Int.add_assoc];exact (h 0 _ (by omega)).symm)

theorem hitAt (h : Movie x r W T U) (t : Nat) (l : t+41*n≤W) :
    hit (run (run x T) t) (port r T-41*↑n) ↔
    hit (run (run x U) t) (port r U-41*↑n) := by
  rw [hit,hit,←run_add,←run_add,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
    Int.add_assoc,Int.add_assoc (port r U),h t _ (by omega),h t _ (by omega)]

/-- Local checks of the first arrival and sixteen eastern sites.
No claim here about a complete half-line at a copied station. -/
def Visible (x : Row) (d : Int) (n : Nat) :=
  First x (d-41*↑n) (72+129*n) ∧
  Has (run x (72+129*n)) (d-41*↑n+1) 16 0xadb

theorem passes (h : Movie x r W T U) (u : Coupler.Panel (run x U) (port r U))
    (v : run x U (port r U+31)=false) (l : 72+170*n≤W) :
    Visible (run x T) (port r T) n := by
  obtain ⟨f,p⟩ := u.send v n
  refine ⟨⟨(hitAt h _ (by omega)).mpr f.1,?_⟩,?_⟩
  · intro t e q
    exact f.2 _ e ((hitAt h t (by omega)).mp q)
  intro i e
  rw [←run_add,show port r T-41*↑n+1+↑i=port r T+(-41*↑n+1+↑i) by omega,h _ _ (by omega),
    show port r U+(-41*↑n+1+↑i)=port r U-41*↑n+1+↑i by omega,run_add]
  exact p.2 i e

theorem waits (h : Movie x r W T U) (u : Coupler.Panel (run x U) (port r U))
    (v : run x U (port r U+31)=true) (t : Nat) (l : t+41*n≤W) :
    ¬hit (run (run x T) t) (port r T-41*↑n) :=
  fun a => (u.block v).1 n t ((hitAt h t l).mp a)

end Rule30.Copper
