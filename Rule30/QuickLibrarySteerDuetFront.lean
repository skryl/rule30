import Rule30.QuickLibrarySteerDuetTrace

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! No single tick is skipped between checkpoints. The
detector is quiet on every site west of the first excursion. -/

def signatures : List Nat := [45,69,96,97,226,109,14,36,253]
def probe (x : Row) := pack (fun i => x (↑i-1)) 8
def read (x : Row) : Option Bool :=
  if x (-137)=x 0 then none else some (signatures.contains (probe x))

def date (s : Bool) (i : Nat) :=
  ((if s then [1,6,23,24,30,31,34,35,36] else
    [12,13,14,15,18,21,22,23,24,27,28,29,35,36,39,40,41,44,49])[i]?).getD 0

theorem arrivalTable : ∀s : Bool,∀i : Fin (distance s),
    date s i.val<period s ∧ reach s (date s i.val)=lower s+i.val ∧
      ∀t : Fin (period s),t.val<date s i.val → reach s t.val<lower s+i.val := by
  decide +kernel

set_option maxHeartbeats 18000000 in
theorem frontTable : ∀s : Bool,∀q : Fin (period s),
    let t := q.val
    reach s t<lower s+distance s ∧ 0<prefixLen s t ∧
      ∀i : Fin (prefixLen s t),
        (ideal s t).testBit i.val=base (↑i.val-↑(2*period s:Nat)-24*↑t) := by
  decide +kernel

variable {x : Row} {j : Int} {s : Bool} {t : Nat}

theorem Send.protect (h : Send x j s) (l : t<period s) (i : Int)
    (e : i<j-↑(reach s t)) : run x t i=wall (j+25*↑t) i := by
  by_cases u : i+↑t<j
  · exact h.protected _ _ u
  let k := (i-(j-↑(2*period s:Nat)+↑t)).toNat
  have v : k<prefixLen s t ∧ j-↑(2*period s:Nat)+↑t+↑k=i :=
    by unfold k prefixLen;omega
  have a := h.trace _ l k (by unfold amount;omega)
  rw [v.2,(frontTable s ⟨t,l⟩).2.2 ⟨k,v.1⟩] at a
  rw [←a,wall];congr 1;dsimp;omega

theorem Send.quiet (h : Send x j s) (l : t<period s) (u : ↑(reach s t)<j) :
    read (run x t)=none := by
  rw [read,if_pos]
  rw [h.protect l _ (by omega),h.protect l _ (by omega)]
  unfold wall base;congr 2;omega

theorem Send.waiting (h : Send x j s) (l : t<period s)
    (u : ↑(lower s+distance s:Nat)≤j) : read (run x t)=none := by
  have a : reach s t<lower s+distance s := (frontTable s ⟨t,l⟩).1
  exact h.quiet l (by omega)

end Rule30.Quick.Seven.Library.Steer.Duet
