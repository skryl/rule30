import Rule30.DoubleTapeRemoteAlarm

/-! Linear finite patch between a fixed 101-cell western stock
and a blank eastern exterior. Moving the work area fixes the
receiver at physical sites −60 through 3. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


def cut (T : Nat) : Int := origin T-101*(28+↑((35*T+100)/101:Nat))
def west : Period := ⟨List.ofFn (fun i : Fin 101 => stock 0 (-1-i.val)), by rw [List.length_ofFn];decide⟩

@[irreducible] def size (r T : Nat) := ((r:Int)-cut T).toNat

theorem linear (r T : Nat) :
    25*T+2113+r≤size r T ∧ size r T≤25*T+2213+r := by
  unfold size cut origin
  omega

def encode (r : Nat) (p : List Bool → Row) (T : List Bool → Nat) : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start w := cut (T w)-site (index (T w))
  data w := List.ofFn fun i : Fin (size r (T w)) => p w (cut (T w)+i.val)

theorem physical {r : Nat} {p : List Bool → Row} {T : List Bool → Nat} {q : Bool}
    (w : List Bool) (h : Terminal (p w) (T w) q) (blank : ∀ j : Int, ↑r≤j → p w j=false) :
    (encode r p T).row w=shift (p w) (site (index (T w))) := by
  funext j
  simp only [Encoding.row,encode,List.length_ofFn,shift]
  split
  · rename_i a
    rw [h.stocked (by unfold cut origin at a;omega)]
    simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
    apply bit.same
    unfold cut at *
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rw [blank _ (by unfold size at *;omega)]
  simp [Period.read]

theorem before (r : Nat) (p : List Bool → Row) (T : List Bool → Nat) (w : List Bool) :
    3<(encode r p T).start w := by
  simp only [encode,cut,origin,site,index]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
